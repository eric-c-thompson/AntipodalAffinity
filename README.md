# AntipodalAffinity

Lean 4 formalization of *Antipodal Reversal Affinity on the Sphere: Exact Moment-Fiber Ranges, Rigidity, and Recovery* by [Eric C. Thompson](https://orcid.org/0009-0001-4127-1742), ORCID 0009-0001-4127-1742. [Paper, all versions](https://doi.org/10.5281/zenodo.24522272) · [Original preprint](https://doi.org/10.5281/zenodo.24522273)

## Coverage

This repository checks the paper’s mathematical results in Lean. All 15 numbered results are proved. Thirteen use the stated formulation. Theorem 4.1 and Proposition 5.3 use a representative of a feasible moment pair, justified by Lemma 2.1. The Section 8 factor-of-three comparison and the unnumbered Section 9 claims on attainment, strictness and equiangular sampling are also proved.

The [correspondence table](THEOREMS.md) links each result to its declarations and gives the exact source statements. See the [verification record](VERIFICATION.md) for build results, two wording qualifications and the independent proof of the quadratic upper bound.

### Version 2 of the paper

The [supplemental Lean file](audit/ManuscriptChecks.lean) proves four additional statements for the revised manuscript. It verifies the change of reference measure in Section 2, the point mass at the degenerate endpoint of Theorem 3.1, and the formulations of Theorem 4.1 and Proposition 5.3 with the prescribed moment pair as input. The [Linux audit](audit/Audit.md) includes the combined axiom scan, replay instructions and build logs. The archived manuscript excerpts in THEOREMS.md and the original verification reports refer to the earlier wording. Result numbers are unchanged.

## Reproduce

Install Git and [elan](https://github.com/leanprover/elan). Extract the ZIP into an empty directory. Run these commands from the directory containing `lakefile.toml`. Elan selects Lean 4.24.0 from `lean-toolchain`. Mathlib is pinned to `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Keep `lake-manifest.json` to retain the other dependency pins.

```sh
lean --version
lake exe cache get
lake build
lake env lean AntipodalAffinity/Verification.lean
lake env lean audit/ManuscriptChecks.lean
```

An uncached installation needs network access. The cache command fetches precompiled dependencies. The root imports [Verification](AntipodalAffinity/Verification.lean), which imports every proof module. The final two commands report dependencies for the original 75 declarations and the four supplements, respectively. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`. Multiple declarations can belong to one manuscript result.

## Credit and scope

OpenAI Codex produced the Lean proofs and correspondence notes from the supplied corrected LaTeX and PDF. Lean checks the formal statements. Reviewers can use the table to assess their correspondence with the paper. No physical interpretation, empirical claim or claim of priority is certified.

Use [CITATION.cff](CITATION.cff) for the software citation. Cite the exact archived software release used and the paper separately. The DOI in the references field identifies the paper across versions.
