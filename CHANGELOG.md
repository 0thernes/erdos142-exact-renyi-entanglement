# Changelog

## [1.0.1] - 2026-12-15

The release aligned the license text with the standard Apache 2.0 license.
The proofs, computational checks and manuscript are unchanged from version 1.0.0.
The Lake package retains its original version, 1.0.0.

Cite [the archived software](https://doi.org/10.5281/zenodo.25241434) at commit
[`079836a271ad`](https://github.com/0thernes/erdos142-exact-renyi-entanglement/tree/079836a271ad20d59cee01f79c45f5e0f1a3abf2).
The archive retains the 1.0.0 labels in `CITATION.cff` and `VERSION`.
The main branch corrects both labels to match the tag and deposit.

## [1.0.0] - 2026-12-15
### Added
- Complete zero-Mathlib Lean 4.35.0 formalization (`RenyiEntanglement`) resolving Anomaly #32 (High-Strangeness Frontier of Erdős Problem #142).
- Multi-kernel verification (`lean`, `leanchecker --fresh`, `leanexport` + `nanoda_bin` Rust kernel) and live negative tamper test.
- Independent non-Lean verification oracle (`python3 scripts/verify_order16_oracle.py`).
- Publication-grade AMS-LaTeX preprint (`paper/main.tex`), frozen PDF (`dist/Donahue_2026_exact_renyi_entanglement.pdf`), and clean arXiv tarball (`dist/arxiv_submission.tar.gz`).
- Palomar v0.4 bundle (`lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`) and Build Standard v1.2.0 metadata.
