# Antipodal Reversal Affinity on the Sphere: Exact Moment-Fiber Ranges, Rigidity, and Recovery

**Author:** [Eric C. Thompson](https://orcid.org/0009-0001-4127-1742)

[![Paper](https://img.shields.io/badge/Paper-Zenodo-blue)](https://doi.org/10.5281/zenodo.24522272)
![Research](https://img.shields.io/badge/Research-Mathematics-blue)
![Lean 4](https://img.shields.io/badge/Lean_4-Formalization_complete-brightgreen)

## Formal Verification — Lean 4

The Lean 4 formalization of *Antipodal Reversal Affinity on the Sphere* is complete and has passed verification on Windows and Linux.

**Verification results**

- **15 of 15 numbered manuscript results** verified, along with the factor-of-three comparison in Section 8.
- **21 Lean modules** successfully built with Lean 4.24.0 and Mathlib.
- **75 named declarations** and **4 supplemental proofs** audited for axiom dependencies.
- **1,180 compiled constants** scanned. Only `propext`, `Classical.choice`, and `Quot.sound` appeared.
- **1,177 constants** replayed through Lean’s kernel, excluding three compiler-generated recursion helpers.

The paper determines the full range of antipodal affinity for a prescribed mean and second-moment matrix. On the two-dimensional sphere, even smooth densities that match every uniform moment through any fixed finite degree can attain every affinity from zero to one. The recovery theorems quantify how a bound on angular Dirichlet energy limits that range.

### Access the formalization

- [Lean 4 source code](AntipodalAffinity/)
- [Verification report and reproduction instructions](VERIFICATION.md)
- [Theorem correspondence](THEOREMS.md)
- [Supplemental proofs for the revised manuscript](audit/ManuscriptChecks.lean)
- [Paper on Zenodo](https://doi.org/10.5281/zenodo.24522272) · [Original preprint](https://doi.org/10.5281/zenodo.24522273)
- [Software citation](CITATION.cff)

The Lean proofs and correspondence table were developed with OpenAI Codex. Verification covers the mathematical statements and does not establish a physical interpretation of the affinity.
