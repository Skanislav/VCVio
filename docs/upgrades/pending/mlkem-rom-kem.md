# ML-KEM IND-CCA in the random-oracle model

`foKEMScheme`, the two-random-oracle Fujisaki-Okamoto KEM, is replaced by `romKEM`, the
single-random-oracle KEM with implicit rejection. `romKEM` is the ML-KEM construction over the
random oracle `g : PublicKeyHash × Message → Coins × SharedSecret`, with the per-random-oracle
tables supplied by `romTableImpl g`. The bridge to the abstract KEM interface is `asKEMScheme`
at `primsWithG`.

The IND-CCA bound for `romKEM` is `romKEM_IND_CCA_Advantage_le`. It composes the single-RO reduction,
the Fujisaki-Okamoto bound, OW-CPA ≤ IND-CPA and the seeded K-PKE IND-CPA bound. The reductions it
uses are `romPrfReduction`, `romIndCpaReduction`, `romKeysReduction`, `romEncReduction`,
`romKeygenExpansionReduction` and `romEncExpansionReduction`, each indexed by the query budgets
`qH₁ qH₂`.

The per-parameter-set corollaries are `mlkem512_IND_CCA_Advantage_le`,
`mlkem768_IND_CCA_Advantage_le` and `mlkem1024_IND_CCA_Advantage_le`. They are conditional on the
hypothesis `KPKE.CoefficientFailureBound`.

The query budget for the single-RO game is `singleRO_IND_CCA_MakesAtMostQueries`.
`singleToTwoRO_IND_CCA_MakesAtMostQueries` converts it to the two-RO budget.

Migration: a proof about `foKEMScheme` moves to `romKEM` with the same security statement shape.
Use `romKEM_IND_CCA_Advantage_le` for a general `g`, or the `mlkemNNN_IND_CCA_Advantage_le`
corollary for a parameter set, supplying the `CoefficientFailureBound` hypothesis.
