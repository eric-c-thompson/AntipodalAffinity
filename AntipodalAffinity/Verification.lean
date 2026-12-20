import AntipodalAffinity.Stability
import AntipodalAffinity.Weak
import AntipodalAffinity.Invisibility
import AntipodalAffinity.Attainment
import AntipodalAffinity.NearRest
import AntipodalAffinity.Quadrature
import AntipodalAffinity.SectorBounds
import AntipodalAffinity.Quadratic
import AntipodalAffinity.Polar

/- Transitive trust audit. Coverage and open obligations are recorded in THEOREMS.md. -/
open AntipodalAffinity

-- 2.1
#print axioms AntipodalAffinity.feasible

-- 3.1
#print axioms AntipodalAffinity.exactDeficit
#print axioms AntipodalAffinity.upper
#print axioms AntipodalAffinity.equality_iff
#print axioms AntipodalAffinity.section_support
#print axioms AntipodalAffinity.zero_drift
#print axioms AntipodalAffinity.boundary
#print axioms AntipodalAffinity.degenerate
#print axioms AntipodalAffinity.degenerate_mass
#print axioms AntipodalAffinity.odd_version

-- 4.1
#print axioms AntipodalAffinity.momentRange
#print axioms AntipodalAffinity.rank_one
#print axioms AntipodalAffinity.upper_atom
#print axioms AntipodalAffinity.lower_atom

-- 4.3
#print axioms AntipodalAffinity.driftEnvelope

-- 5.1
#print axioms AntipodalAffinity.stability
#print axioms AntipodalAffinity.concentration
#print axioms AntipodalAffinity.tv_bound

-- 5.2
#print axioms AntipodalAffinity.tvInstability

-- 5.3
#print axioms AntipodalAffinity.weakStability

-- 6.1
#print axioms AntipodalAffinity.finite_invisibility
#print axioms AntipodalAffinity.smooth_zero
#print axioms AntipodalAffinity.smooth_positive
#print axioms AntipodalAffinity.smooth_ranges
#print axioms AntipodalAffinity.chi_positive
#print axioms AntipodalAffinity.chi_unit

-- 7.1
#print axioms AntipodalAffinity.recovery
#print axioms AntipodalAffinity.pointwise
#print axioms AntipodalAffinity.pointwise_sharp
#print axioms AntipodalAffinity.recoveryL2
#print axioms AntipodalAffinity.spectral_gaps
#print axioms AntipodalAffinity.modes_dense
#print axioms AntipodalAffinity.Sobolev.mode_pair

-- 7.2
#print axioms AntipodalAffinity.trial_witness
#print axioms AntipodalAffinity.D_lower
#print axioms AntipodalAffinity.D_upper
#print axioms AntipodalAffinity.recovery_order
#print axioms AntipodalAffinity.D_remainder
#print axioms AntipodalAffinity.smallEnergy
#print axioms AntipodalAffinity.no_global_bound

-- Section 8
#print axioms AntipodalAffinity.binary_eq
#print axioms AntipodalAffinity.binary_expansion
#print axioms AntipodalAffinity.near_inverse
#print axioms AntipodalAffinity.nearRest

-- 9.1
#print axioms AntipodalAffinity.legendreIntegral

-- 9.2
#print axioms AntipodalAffinity.sep_nonempty
#print axioms AntipodalAffinity.separationLower
#print axioms AntipodalAffinity.nextOdd_spec
#print axioms AntipodalAffinity.nextEven_spec
#print axioms AntipodalAffinity.sector_formula
#print axioms AntipodalAffinity.sector_sobolev
#print axioms AntipodalAffinity.sector_integrals
#print axioms AntipodalAffinity.sector_energy
#print axioms AntipodalAffinity.sector_witness
#print axioms AntipodalAffinity.sector_asymptotic
#print axioms AntipodalAffinity.sectorBounds

-- 9.4
#print axioms AntipodalAffinity.radauGap
#print axioms AntipodalAffinity.RightRadau.root
#print axioms AntipodalAffinity.radau_separation

-- 9.5
#print axioms AntipodalAffinity.capMass

-- 9.6
#print axioms AntipodalAffinity.quadraticLower
#print axioms AntipodalAffinity.quadraticEnergy
#print axioms AntipodalAffinity.separation_order

-- Section 9, attainment
#print axioms AntipodalAffinity.attainment
#print axioms AntipodalAffinity.strict_separation

-- Section 9, equiangular alternative
#print axioms AntipodalAffinity.gridW_lower
#print axioms AntipodalAffinity.arc_wave
#print axioms AntipodalAffinity.grid_moment
#print axioms AntipodalAffinity.grid_gap
#print axioms AntipodalAffinity.latitude_grid
#print axioms AntipodalAffinity.grid_localization
#print axioms AntipodalAffinity.periodic_rule
#print axioms AntipodalAffinity.latitude_exact
#print axioms AntipodalAffinity.Window.support_gap
#print axioms AntipodalAffinity.Window.energy_bound
