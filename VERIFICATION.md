# Verification record

## Scope

The corrected LaTeX and supplied PDF agree on 8 theorems, 2 propositions, 4 lemmas and 1 corollary. There is no appendix. All 15 numbered results are covered (100%). Thirteen are VERIFIED and two are VERIFIED BY EQUIVALENT FORMULATION. The additional Section 8 consequence is VERIFIED. The counts for PARTIALLY VERIFIED, CORRECTED AND VERIFIED and UNVERIFIED are all zero. The two unnumbered Section 9 paragraphs are recorded separately in [THEOREMS.md](THEOREMS.md).

## Checks on Windows x64

Lean 4.24.0 (commit `797c613`), Lake 5.0.0-src+797c613, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The tests reused the pinned dependency checkouts and matching compiled Mathlib cache. Installation over the network on a blank machine was not tested.

| Check | Outcome |
|---|---|
| `lean --version`, `lake --version` and `git rev-parse HEAD` in each dependency | Versions and all nine revisions matched the toolchain and manifest. No tracked dependency files had changed. |
| `lake build` | Passed all 2,677 Lake jobs. All 21 project sources are reachable from the root import. |
| Move the project's `.lake/build` out of the repository, confirm absence, then `lake build` | Passed with no warnings or errors. |
| Extract the repository into a new directory, supply only `.lake/packages`, then `lake build` | Passed with no warnings or errors. The final archive passed CRC checks. All 29 files match the tested tree after the Markdown updates. The Lean sources, configuration and dependency pins are byte-identical to those built. |
| `lake env lean AntipodalAffinity/Verification.lean` in the fresh directory | Passed. All 75 transitive axiom reports matched the inventory. Only `propext`, `Classical.choice` and `Quot.sound` occurred. |
| `lake env lean --run ../Replay.lean` | Passed. Lean’s `Environment.replay` checked 1,177 compiled constants from 21 modules against a fresh environment containing only the external imports. |
| Static inspection of project Lean files and imports | No `sorry`, `admit`, `sorryAx`, custom axioms, unsafe declarations, external proof oracles or kernel bypasses found. Every listed result is covered by the audit. |

The 15 numbered statements were compared with the formal declarations and checked against the corrected LaTeX in the inventory. No strengthened hypothesis or weakened conclusion was identified. The project has 9,311 physical Lean lines, including comments and whitespace. Of 680 explicit top-level declarations, 75 are named in the axiom audit and 605 support the proofs. The source totals exclude generated projections and recursors. The 1,177 compiled constants include generated declarations. The audit uses Lean’s kernel and `#print axioms`. Replay uses the same Lean kernel. No independent kernel implementation was installed. A successful build checks formal statements. The correspondence with the source is a separate mathematical review.

## Mathematical qualifications

The phrase “any measure dominating both” in Section 2 needs a density qualification. Counting measure on the sphere dominates normalized area but admits no such density. Integrating over each singleton would force the density to vanish everywhere. Use “a measure with respect to which both probabilities have densities,” or require a σ-finite dominating measure. The canonical finite symmetrization always works. For reversal affinity, `chi_ref` proves invariance under replacement by a common σ-finite reference.

The degenerate two-point support in Theorem 3.1 is that of S. For P the support is contained in that pair and can be a singleton at s=1, as for a point mass. `degenerate_mass` gives the two exact S-masses. This is consistent with the preceding clause of Theorem 3.1. Neither point changes a numbered result.

## Proof choices

Theorem 7.2 uses polynomial projection and a weighted spectral estimate for an absolute remainder constant of 512. For 9.2, the sector density is π(1−Pₙ(cos θ)) max(sin(ℓφ),0). Integration by parts on angular sectors verifies its weak gradient. Frequency cancellation yields exact moments, and the energy is the stated finite-degree upper bound.

## Quadratic construction

Theorem 9.6 uses the equiangular weight W with m = ⌊N/2⌋ and K = 2N+1. Choose one smooth nonnegative function b supported on [3/4,4/5], scaled so the integral of b(cos t) over [0,π] is 2. The density at colatitude t is b(cos(Kt)) W(t) / sin t, defined by zero at the poles. The open neighborhoods on which it vanishes remove both singularities. The periodic window annihilates frequencies 1 through K−1. Multiplying by W restores the required moments. The estimates in [Grid](AntipodalAffinity/Grid.lean) and [Quadratic](AntipodalAffinity/Quadratic.lean) control the profile even near the poles. The two closed supports have a gap of at least π/(2K).

The lower constant is 2. For a common positive bound B for b and its derivative on [−1,1], the upper constant is max(2,(104B)²). The theorem proves existence for every N, including zero. This proof replaces the manuscript’s convolution of Radau latitude measures. Lemma 9.4 takes an arbitrary right-endpoint Radau rule as in the paper and proves the node estimate. The construction for 9.6 needs no existence theorem for that rule. The local mass bound of 9.5 is proved separately.

<details>
<summary>Reproduce the optional kernel replay</summary>

Save this block as `Replay.lean` one directory above the repository. From the repository after building, run `lake env lean --run ../Replay.lean`. The implementation keeps the stability and recovery branches separate after their shared dependencies because a private lemma and a public theorem have the same short name. A single merged replay cannot resolve their normalized names. It omits three compiler-generated recursion helpers for `legPair`, `gridW` and `cofactor`. Their safe defining equations and proof dependencies are checked.

```lean
import Lean
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let root := `AntipodalAffinity
  let mut todo := #[root]
  let mut deps : Array Import := #[]
  let mut groups : Array (Std.HashMap Name ConstantInfo) := #[{}, {}, {}]
  let mut i := 0
  while h : i < todo.size do
    let n := todo[i]
    let (m, _) ← readModuleData (← findOLean n)
    for d in m.imports do
      if root.isPrefixOf d.module then
        unless todo.contains d.module do todo := todo.push d.module
      else
        deps := deps.push d
    let k := if [`AntipodalAffinity.Basic, `AntipodalAffinity.Deficit,
        `AntipodalAffinity.MomentRange].contains n then 0
      else if [`AntipodalAffinity.Stability, `AntipodalAffinity.Weak].contains n then 1
      else 2
    for c in m.constants do
      if c.isPartial && c.name.toString.endsWith "._unsafe_rec" then
        IO.println s!"Compiler helper {c.name}"
        continue
      if c.isUnsafe || c.isPartial || c matches .axiomInfo _ then
        throw <| IO.userError s!"Unexpected declaration {c.name}"
      groups := groups.modify k (·.insert c.name c)
    i := i + 1
  let base ← importModules deps {} 0
  let mut shared := base
  let mut seen : NameSet := {}
  for j in [:3] do
    let cs := groups[j]!.filter fun n _ => !(shared.contains n)
    let checked ← shared.replay cs
    for (n, _) in cs do
      unless (checked.toKernelEnv.find? n).isSome do throw <| IO.userError s!"Missing {n}"
      seen := seen.insert n
    if j == 0 then shared := checked
  IO.println s!"Kernel replay passed for {seen.size} constants from {todo.size} modules"
```

</details>
