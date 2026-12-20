# Antipodal reversal affinity | Lean audit

20 December 2026 · Linux x86-64 · Lean 4.24.0 (797c613) · Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7

This report describes the original 29-file archive named in integrity.log. This release adds the audit directory and updates documentation and citation metadata. Lean source files, build settings and dependency pins remain byte-identical to those audited.

## Conclusion

The build and the review support the claim that all 15 numbered results and the mathematical comparison in Section 8 have machine-checked proofs. See Correspondence.md for scope and representations. The edited wording in ManuscriptEdits.tex addresses two narrow issues. No change to a main bound, hypothesis of a numbered result, or construction is needed.

| Check | Observed result |
| --- | --- |
| Archive and source | All 29 files intact, 21 Lean modules reachable, 9,311 source lines |
| Fresh project build | Passed all 2,677 Lake jobs without warnings |
| Named declarations | All 75 names matched the axiom output in build.log, extracted into named.log |
| Expanded dependency scan | All 1,180 compiled project constants scanned. Only propext, Classical.choice and Quot.sound occurred |
| Replay using Lean's kernel | 1,177 constants passed. Three compiler-generated recursion helpers were excluded from replay and included in the expanded dependency scan |
| Supplemental statements | All four passed and used only the same three axioms |

The manuscript comparison is a mathematical review. Formal verification applies to the Lean propositions. The separate replay repeats kernel checking with Lean itself, with no second kernel implementation.

## Reproduction

The audit directory is included. From the project root containing lakefile.toml, run the following commands with Git and the specified Lean toolchain.

```sh
lake exe cache get
lake build
lake env lean AntipodalAffinity/Verification.lean
lake env lean audit/ManuscriptChecks.lean
lake env lean --run audit/AllAxioms.lean
lake env lean --run audit/Replay.lean
```

The Linux run began with an empty project build directory. The nine Git dependencies were checked out at their manifest revisions. The ProofWidgets v0.0.74 tag was fetched explicitly for its release. The run used the precompiled Mathlib cache for the 2,640 required dependency files. The project proofs themselves were built from the supplied sources. See integrity.log for the input checksum and pins.

## Four additional formal checks

- **affinityReference** generalizes the repository’s chi_ref argument to arbitrary probabilities P and Q. A common σ-finite dominating measure yields the same integral as the canonical reference.
- **degenerateEndpoint** proves that when s = ‖q‖ = 1, P is concentrated at a single point. Without the norm equality, s = 1 alone does not suffice. For instance, equal masses on the first two coordinate vectors give q = (1,1,0) on the two-sphere and s = 1.
- **rangeForPair** derives Theorem 4.1 directly from the feasibility inequalities and trace condition, including both finite endpoints and positivity of rank.
- **stabilityForPair** derives Proposition 5.3 from the same numerical conditions, including compactness and the uniform neighborhood conclusion.

ManuscriptChecks.lean imports the original Weak module. The four proofs are additional declarations. Their axiom reports are separate from the 75 in the original release.

## Files

Correspondence.md discusses each statement and the conventions used in the Lean definitions. ManuscriptEdits.tex contains proposed replacement text. Replay.lean reproduces the optional code block from VERIFICATION.md. AllAxioms.lean independently scans the union of the transitive dependencies of the compiled project constants. The log files preserve the build, original named audit, supplement audit, expanded scan and kernel replay. The replay uses the same Lean kernel as the build and splits the project into groups as documented by the original author.
