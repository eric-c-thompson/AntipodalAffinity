# Verification record

The formalization covers all 15 numbered results in the [paper](https://doi.org/10.5281/zenodo.24522272) and the mathematical comparison in Section 8. The [correspondence table](THEOREMS.md) identifies the Lean declarations for each result and additional claims in Section 9.

## Reproduce the checks

Use Lean 4.24.0 and the dependency revisions in lake-manifest.json. Run the following commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean AntipodalAffinity/Verification.lean
lake env lean audit/ManuscriptChecks.lean
lake env lean --run audit/AllAxioms.lean
lake env lean --run audit/Replay.lean
```

## Recorded results

The core project built on Windows and Linux x86-64 with the pinned Mathlib cache. The Linux run used an empty project build directory and passed all 2,677 Lake jobs. The following counts refer to the audited core and the separately checked supplement.

| Check | Result |
| --- | --- |
| Named declarations | 75 core declarations and four supplemental proofs passed |
| Transitive axiom scan | 1,180 compiled constants across 21 modules, including three generated recursion helpers |
| Kernel replay | 1,177 constants passed, excluding the three generated helpers |

The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`. Replay uses Lean’s own kernel. It checks the stability and recovery branches separately after their shared imports to avoid a collision between normalized declaration names. The generated helpers for legPair, gridW and cofactor are excluded from replay.

## Supplemental results

[ManuscriptChecks.lean](audit/ManuscriptChecks.lean) proves four statements.

- **affinityReference** proves invariance under a common σ-finite dominating measure for any pair of probabilities.
- **degenerateEndpoint** proves that the original law is concentrated at one point when s = ‖q‖ = 1. In Theorem 3.1 the two equal masses belong to the symmetrized law.
- **rangeForPair** derives Theorem 4.1 directly from the numerical feasibility conditions.
- **stabilityForPair** derives Proposition 5.3 from the same conditions.

## Proof choices

Theorem 7.2 uses polynomial projection and a weighted spectral estimate for an absolute remainder constant of 512. For 9.2, the sector density is π(1−Pₙ(cos θ)) max(sin(ℓφ),0). Integration by parts on angular sectors verifies its weak gradient. Frequency cancellation yields exact moments, and the energy is the stated finite-degree upper bound.

## Quadratic construction

Theorem 9.6 uses the equiangular weight W with m = ⌊N/2⌋ and K = 2N+1. Choose one smooth nonnegative function b supported on [3/4,4/5], scaled so the integral of b(cos t) over [0,π] is 2. The density at colatitude t is b(cos(Kt)) W(t) / sin t, defined by zero at the poles. The open neighborhoods on which it vanishes remove both singularities. The periodic window annihilates frequencies 1 through K−1. Multiplying by W restores the required moments. The estimates in [Grid](AntipodalAffinity/Grid.lean) and [Quadratic](AntipodalAffinity/Quadratic.lean) control the profile even near the poles. The two closed supports have a gap of at least π/(2K).

The lower constant is 2. For a common positive bound B for b and its derivative on [−1,1], the upper constant is max(2,(104B)²). The theorem proves existence for every N, including zero. This proof replaces the manuscript’s convolution of Radau latitude measures. Lemma 9.4 takes an arbitrary right-endpoint Radau rule as in the paper and proves the node estimate. The construction for 9.6 needs no existence theorem for that rule. The local mass bound of 9.5 is proved separately.