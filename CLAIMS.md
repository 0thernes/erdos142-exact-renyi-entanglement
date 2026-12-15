# Claims Ledger — `RenyiEntanglement`

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`), Independent Researcher, Spokane, Washington, USA
- **Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.
- **Scope:** Anomaly #32 (High-Strangeness Frontier of Erdős Problem #142)

| ID | Claim | Verification Source | Status |
|---|---|---|---|
| C1 | Exact k-th spectral moment law N^k Tr(rho^k) = sum A_i^k and flat dyadic integer collapse for all k >= 1 | Lean 4.35.0 kernel (`RenyiEntanglement.rectUnion_kth_moment`, `flat_rect_all_renyi_exact`, `dyadic_flat_rect_exact_integer_bits`) | Kernel-proved (zero Classical.choice) |
| C2 | Pauli Renyi-2 Integer Mirage on 2 K_{16,16} + 4 K_{8,8}: Tr(rho^2) = 1/4 yet Tr(rho^3) = 11/144 > 1/16 | Lean 4.35.0 kernel (`RenyiEntanglement.pauli_renyi2_mirage_theorem`) | Kernel-proved (zero axioms []) |
| C3 | All 14 groups of order 16 satisfy group axioms and have exactly 68 index-2 subgroups (29 abelian + 39 non-abelian) | Lean 4.35.0 kernel (`all14_group_axioms`, `each_group_index2_counts`, `abelian_partition_exact`) | Kernel-proved (zero axioms []) |
| C4 | Exhaustive alpha_4(G), |E_4(G)|, Tr(rho^2), Tr(rho^3), rectangularity, and block count B for all 14 groups and all 68 index-2 cuts (56 + 3 + 6 + 3 = 68) | Lean 4.35.0 kernel (`atlas_C16`..`atlas_SG16_3`, `complete_order16_68cut_dichotomy`) | Kernel-proved (zero Classical.choice) |
| C5 | Independent exact rational verification of all 14 groups and 68 cuts | Independent Python `fractions.Fraction` oracle (`scripts/verify_order16_oracle.py`) | Computationally cross-checked (100% match) |
