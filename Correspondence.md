# Review of manuscript statements

The reference is Antipodal_Affinity_Quadratic_Corrected.tex, checked against the saved PDF of the same title. All 15 numbered result excerpts in THEOREMS.md occur in the TeX source after whitespace normalization. The Section 8 excerpt keeps the equations and omits physical commentary. The two additional Section 9 excerpts also match. Text matching checks the inventory. The following separate review concerns the mathematical meaning of the Lean statements.

| Result | Check against Lean |
| --- | --- |
| Lemma 2.1 | Both directions for the pseudoinverse and block positivity tests, plus finite atomic representation. The pseudoinverse projects to the range and removes the kernel component of a preimage. |
| Theorem 3.1 | Exact nonnegative deficit, equality characterization, two sections, zero drift and boundary. The two half masses belong to S. See degenerateEndpoint in the supplement for the original measure. |
| Theorem 4.1 | Singleton for rank one, closed interval for rank at least two, finite atomic endpoints. The supplemental rangeForPair starts from the matrix conditions and also verifies that rank zero is impossible. |
| Corollary 4.3 | Both envelope inequalities and the rank-one necessity when the mean is nonzero. |
| Theorem 5.1 | Exact identity, concentration in mean square, tail estimate and total variation bound. The latter holds in Lean without requiring zero drift. |
| Proposition 5.2 | Fixed moments in dimension three, convergence in affinity and distance one from every maximizer at each index. |
| Proposition 5.3 | Weak cluster points, compact maximizing set and a uniform neighborhood conclusion. The supplemental stabilityForPair takes the matrix conditions directly. |
| Theorem 6.1 | Atomic singular pair, full mixture interpolation, smooth zero witness and the positive smooth range. Smooth witnesses have smooth ambient extensions. |
| Theorem 7.1 | Three upper bounds, density floor refinement and pointwise optimality. Sharpness pertains to the pointwise inequality. |
| Theorem 7.2 | Supremum over admissible pairs, fixed-energy order, small-energy asymptotics, explicit uniform upper remainder 512, lower threshold and violation of the candidate global bound. |
| Section 8 | One-sided score expansion and upper bound, plus the binary expansion. The bound on full affinity need not be an equality. |
| Lemma 9.1 | Positive even degrees, exact harmonic number and bounded logarithmic remainder. |
| Theorem 9.2 | Finite lower and upper bounds, explicit sector function and weak derivative, exact energy and asymptotic upper coefficient. |
| Lemma 9.4 | Separation for any positive right-endpoint rule with the stated exactness. This conditional lemma does not construct the Radau rule. |
| Lemma 9.5 | Uniform cap bound for all positive probability measures matching moments through degree 2k−2. |
| Theorem 9.6 | Uniform constants for all N including zero, both quadratic bounds, smooth axisymmetric witnesses, antipodal support gap and uniform bounds on the profile and tangential gradient. The witness uses a periodic window on the equiangular grid. |

## What mathematical judgment remains

The repository defines the sphere as the Euclidean unit sphere, probability laws by their measures, and moments by the mean vector and the second moment as an endomorphism. The normalized sphere measure uses volume.toSphere. Degree-bounded tests are spans of coordinate monomials. The H¹ condition uses a square-integrable function and a square-integrable tangential field satisfying integration by parts against projected constant vectors times ambient C¹ functions. These tests span smooth tangential fields by taking their Cartesian components. The gradient of the smooth witness in Theorem 9.6 is computed explicitly in Window.latitude_ok and bounded in Window.norms. Reading these representations as the conventional mathematical objects in the paper is part of the correspondence review.

The proof in Lean for Theorem 9.6 bypasses the manuscript's Radau smoothing argument. The separate node and cap lemmas were checked. The inventory also covers attainment, strictness, and equiangular sampling. This review makes no claim that each step of the printed proofs, every remark, numerical illustration, reference, historical assertion, or physical interpretation has been formally proved.
