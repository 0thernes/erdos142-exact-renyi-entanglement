# Exact-Integer Renyi-alpha Entanglement Splitting & Order-16 Atlas

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Repository:** [https://github.com/0thernes/erdos142-exact-renyi-entanglement](https://github.com/0thernes/erdos142-exact-renyi-entanglement)  
**Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.  
**Toolchain:** Standalone, zero-Mathlib **Lean 4.35.0** (`leanprover/lean4:v4.35.0`).  
**Scope:** Anomaly #32 (High-Strangeness Frontier of Erdős Problem #142).

---

## 5-Second Axiom & Verification Audit

Run:
```bash
lake build && lake env lean -DwarningAsError=true RenyiEntanglement/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh RenyiEntanglement
```

Verbatim `#print axioms` output (`RenyiEntanglement/VerifyAxioms.lean`):
```text
'RenyiEntanglement.rect_gram_power_trace' depends on axioms: [propext, Quot.sound]
'RenyiEntanglement.rectUnion_kth_moment' depends on axioms: [propext, Quot.sound]
'RenyiEntanglement.flat_rect_all_renyi_exact' depends on axioms: [propext, Quot.sound]
'RenyiEntanglement.dyadic_flat_rect_exact_integer_bits' depends on axioms: [propext, Quot.sound]
'RenyiEntanglement.pauli_renyi2_mirage_theorem' does not depend on any axioms
'RenyiEntanglement.nonflat_rect_exact_moments' does not depend on any axioms
'RenyiEntanglement.iso_triple_purity_strict_chain' does not depend on any axioms
'RenyiEntanglement.pauli_three_phase_strict_chain' does not depend on any axioms
'RenyiEntanglement.Order16.all14_group_axioms' does not depend on any axioms
'RenyiEntanglement.Order16.each_group_index2_counts' does not depend on any axioms
'RenyiEntanglement.Order16.abelian_partition_exact' does not depend on any axioms
'RenyiEntanglement.Order16.iso_triple_identical_spectrum_and_4aps' does not depend on any axioms
'RenyiEntanglement.Order16.atlas_C16' depends on axioms: [propext]
'RenyiEntanglement.Order16.atlas_C4xC4' depends on axioms: [propext]
'RenyiEntanglement.Order16.atlas_C8xC2' depends on axioms: [propext]
'RenyiEntanglement.Order16.atlas_C4xC2xC2' depends on axioms: [propext]
'RenyiEntanglement.Order16.atlas_C2_4' does not depend on any axioms
'RenyiEntanglement.Order16.atlas_Q8xC2' depends on axioms: [propext]
'RenyiEntanglement.Order16.atlas_C4_C4' depends on axioms: [propext]
'RenyiEntanglement.Order16.atlas_Pauli' depends on axioms: [propext]
'RenyiEntanglement.Order16.atlas_SD16' depends on axioms: [propext]
'RenyiEntanglement.Order16.atlas_D16' depends on axioms: [propext]
'RenyiEntanglement.Order16.atlas_M16' depends on axioms: [propext]
'RenyiEntanglement.Order16.atlas_Q16' depends on axioms: [propext]
'RenyiEntanglement.Order16.atlas_D8xC2' depends on axioms: [propext]
'RenyiEntanglement.Order16.atlas_SG16_3' depends on axioms: [propext]
'RenyiEntanglement.Order16.complete_order16_68cut_dichotomy' does not depend on any axioms
```

See `VERIFICATION_RECEIPT.txt` for verbatim multi-kernel (`lean`, `leanchecker --fresh`, `nanoda_bin` Rust kernel, and live negative tamper test) logs.

---

## Package Contents

- **Lean 4.35.0 Library:** `RenyiEntanglement.lean` and `RenyiEntanglement/*.lean` (zero `sorry`, zero `native_decide`, zero custom axioms)
- **Palomar v0.4 Targets:** `lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`
- **White Paper:** `paper/main.tex` · Frozen PDF: `dist/Donahue_2026_exact_renyi_entanglement.pdf` · arXiv Tarball: `dist/arxiv_submission.tar.gz`
- **Build Standard v1.2.0 Metadata:** `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `LICENSE` (Apache-2.0), `LICENSE-DOCS` (CC-BY-4.0), `VERSION`, `CHANGELOG.md`, `CHECKSUMS.sha256`

## Licensing
- Lean 4 code and scripts: **Apache-2.0** (`LICENSE`), Copyright 2026 Alexander Stephen Donahue.
- Papers and documentation: **CC-BY-4.0** (`LICENSE-DOCS`), Copyright 2026 Alexander Stephen Donahue.
