# ML-KEM IND-CCA in the random-oracle model

`MLKEM.foKEMScheme`, the two-random-oracle Fujisaki-Okamoto KEM of K-PKE, is removed. Use
`MLKEM.romKEM`, the single-random-oracle transform `FujisakiOkamoto.singleRO` of
`KPKE.asExplicitCoins` with implicit rejection by `prfJ`. One random oracle `G` maps `(H(ek), m)`
to the coins and the shared key, as in FIPS 203.

```lean
-- before
MLKEM.foKEMScheme params ring encoding prims
-- after
MLKEM.romKEM params ring encoding prims
```

A statement about `foKEMScheme` changes in three places:

- The instance arguments are `[DecidableEq encoding.EncodedU] [DecidableEq encoding.EncodedV]`
  in place of `[DecidableEq (KPKE.Ciphertext params encoding)]`.
- The oracles are `FujisakiOkamoto.singleROOracleSpec PublicKeyHash Message Coins SharedSecret`:
  one hash oracle on `PublicKeyHash × Message` that returns `Coins × SharedSecret`, in place of
  the coin oracle and the key oracle of the two-oracle transform.
- Games run under the runtime `FujisakiOkamoto.singleRORuntime`, at `PKHash := PublicKeyHash`.

A proof that needs the two-oracle KEM uses `FujisakiOkamoto.UTransformSecurity.uKEM` at
`KPKE.asExplicitCoins params ring encoding prims` and `prfJ params encoding prims`.
`twoROAdversary adv` is the adversary against it built from a `romKEM` adversary `adv`.

`romKEM` relates to `MLKEM.asKEMScheme` through a fixed table `g` for `G`: under `romTableImpl g`,
key generation, encapsulation and decapsulation of `romKEM` are those of `asKEMScheme` at
`primsWithG params encoding prims g` (`simulateQ_romKEM_keygen`, `simulateQ_romKEM_encaps`,
`simulateQ_romKEM_decaps`).

## The bound

`romKEM_IND_CCA_Advantage_le` bounds the IND-CCA advantage of an adversary `adv` against `romKEM`.
It takes the `δ`-correctness of `KPKE.asExplicitCoins` and the query budget
`FujisakiOkamoto.singleRO_IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂`, with hash budgets
`qH₁`, `qH₂` and decapsulation budgets `qD₁`, `qD₂` before and after the challenge.
`FujisakiOkamoto.singleToTwoRO_IND_CCA_MakesAtMostQueries` turns that budget into the two-oracle
budget of `twoROAdversary adv`.

The bound names its reductions. `romPrfReduction adv` depends on the adversary alone.
`romIndCpaReduction`, `romKeysReduction`, `romEncReduction`, `romKeygenExpansionReduction` and
`romEncExpansionReduction` each take `adv qH₁ qH₂`.

`mlkem512_IND_CCA_Advantage_le`, `mlkem768_IND_CCA_Advantage_le` and
`mlkem1024_IND_CCA_Advantage_le` state the bound at the three parameter sets. They take the
hypothesis `KPKE.CoefficientFailureBound`, which is not proved.
