import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

noncomputable section
open MeasureTheory Filter Asymptotics
namespace AntipodalAffinity

/-- Value and derivative in the Legendre recurrence, normalized at 1. -/
def legPair : ℕ → ℝ → ℝ × ℝ
  | 0, _ => (1,0)
  | n+1, x =>
    let a := legPair n x
    (x * a.1 + (x^2-1) * a.2 / (n+1:ℝ), x * a.2 + (n+1:ℝ) * a.1)

def leg (n : ℕ) (x : ℝ) := (legPair n x).1
def slope (n : ℕ) (x : ℝ) := (legPair n x).2
def flux (n : ℕ) (x : ℝ) := (x^2-1) * slope n x
def eig (n : ℕ) : ℝ := n * (n+1:ℝ)

@[simp] lemma leg_zero (x) : leg 0 x = 1 := rfl
@[simp] lemma slope_zero (x) : slope 0 x = 0 := rfl
lemma leg_succ (n : ℕ) (x) :
    leg (n+1) x = x * leg n x + flux n x / (n+1:ℝ) := rfl
lemma slope_succ (n : ℕ) (x) :
    slope (n+1) x = x * slope n x + (n+1:ℝ) * leg n x := rfl

/-- The standard three-term recurrence fixes the normalization unambiguously. -/
theorem bonnet (n : ℕ) (x : ℝ) :
    (n+2:ℝ) * leg (n+2) x =
      (2*n+3:ℝ) * x * leg (n+1) x - (n+1:ℝ) * leg n x := by
  rw [leg_succ (n+1), leg_succ n, flux, flux, slope_succ]
  push_cast
  field_simp
  ring

@[simp] lemma leg_one (n) : leg n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [leg_succ, flux, ih]

@[simp] lemma leg_neg_one (n) : leg n (-1) = (-1:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih => simp [leg_succ, flux, ih, pow_succ]

lemma leg_diff (n : ℕ) (x : ℝ) :
    HasDerivAt (leg n) (slope n x) x ∧ HasDerivAt (flux n) (eig n * leg n x) x := by
  induction n with
  | zero =>
    simp only [leg_zero, slope_zero, eig, Nat.cast_zero, zero_mul]
    rw [show flux 0 = fun _ => 0 by ext y; simp [flux]]
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  | succ n h =>
    have h1 : leg (n+1) = fun y => y * leg n y + flux n y / (n+1:ℝ) := rfl
    have h2 : flux (n+1) = fun y =>
        y * flux n y + (n+1:ℝ) * ((y^2-1) * leg n y) := by
      ext y
      simp only [flux, slope_succ]
      ring
    constructor
    · rw [h1, slope_succ]
      convert ((hasDerivAt_id' x).mul h.1).add (h.2.div_const (n+1:ℝ)) using 1
      unfold eig
      field_simp
      ring
    · rw [h2,leg_succ]
      have h3 := ((hasDerivAt_id' x).pow 2).sub_const 1
      convert ((hasDerivAt_id' x).mul h.2).add ((h3.mul h.1).const_mul (n+1:ℝ)) using 1
      simp only [eig, flux, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.reduceSub,
        pow_one, Pi.pow_apply]
      field_simp
      ring

@[fun_prop] lemma continuous_leg (n) : Continuous (leg n) :=
  continuous_iff_continuousAt.mpr fun x => (leg_diff n x).1.continuousAt

@[fun_prop] lemma continuous_slope (n) : Continuous (slope n) := by
  induction n with
  | zero => exact continuous_const
  | succ n h => exact (continuous_id.mul h).add (continuous_const.mul (continuous_leg n))

lemma leg_orth {m n : ℕ} (h : m < n) :
    (∫ x in (-1:ℝ)..1, leg n x * leg m x) = 0 := by
  let W (x : ℝ) := flux n x * leg m x - flux m x * leg n x
  have hd (x : ℝ) : HasDerivAt W ((eig n - eig m) * (leg n x * leg m x)) x := by
    convert (((leg_diff n x).2.mul (leg_diff m x).1).sub
      ((leg_diff m x).2.mul (leg_diff n x).1)) using 1
    unfold flux
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (-1:ℝ)) (b := 1) (fun x _ => hd x)
    ((continuous_const.mul ((continuous_leg n).mul (continuous_leg m))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at he
  have hn : eig n - eig m ≠ 0 := by
    have hh : (m:ℝ) < n := by exact_mod_cast h
    unfold eig
    nlinarith
  apply (mul_eq_zero.mp ?_).resolve_left hn
  rw [he]; simp [W, flux]


lemma slope_step (m : ℕ) (x : ℝ) :
    slope (m+2) x = slope m x + (2*m+3:ℝ) * leg (m+1) x := by
  rw [slope_succ (m+1), slope_succ m, leg_succ m, flux]
  push_cast
  field_simp
  ring

lemma slope_orth {n m : ℕ} (h : m < n) :
    (∫ x in (-1:ℝ)..1, leg n x * slope m x) = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp
    | 1 =>
      have h0 : 0 < n := by omega
      simpa [show slope 1 = fun _ => 1 by ext; simp [slope_succ]] using leg_orth h0
    | m+2 =>
      have he : ∀ x, leg n x * slope (m+2) x =
          leg n x * slope m x + (2*m+3:ℝ) * (leg n x * leg (m+1) x) := by
        intro x
        rw [slope_step]
        ring
      simp_rw [he]
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
        ih m (by omega) (by omega), leg_orth (by omega : m+1 < n)]
      ring

lemma leg_step (m : ℕ) (x : ℝ) :
    leg (m+2) x - leg m x =
      (x^2 - 1) * (1 / (m+1:ℝ) + 1 / (m+2:ℝ)) * slope (m+1) x := by
  rw [leg_succ (m+1), leg_succ m, flux, flux, slope_succ]
  push_cast
  have hp : (m:ℝ)+1+1 = m+2 := by ring
  rw [hp]
  field_simp
  ring

def integrand (n m : ℕ) (x : ℝ) :=
  (1 - leg n x) * (1 - leg m x) / (1 - x ^ 2)

lemma even_integral (n k : ℕ) (h : 2*k ≤ n) :
    IntervalIntegrable (integrand n (2*k)) volume (-1) 1 ∧
    (∫ x in (-1:ℝ)..1, integrand n (2*k) x) = 2 * (harmonic (2*k) : ℝ) := by
  induction k with
  | zero =>
    rw [Nat.mul_zero, show integrand n 0 = fun _ => 0 by ext; simp [integrand]]
    simp
  | succ k ih =>
    rw [Nat.mul_succ] at h ⊢
    obtain ⟨hi,he⟩ := ih (by omega)
    let m := 2*k
    let c : ℝ := 1 / (m+1:ℝ) + 1 / (m+2:ℝ)
    let g := fun x => c * (slope (m+1) x - leg n x * slope (m+1) x)
    have hc : Continuous g := by unfold g; fun_prop
    have hg : (∫ x in (-1:ℝ)..1, g x) = 2 * c := by
      have ht : (∫ x in (-1:ℝ)..1, slope (m+1) x) = 2 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ => (leg_diff (m+1) x).1) ((continuous_slope _).intervalIntegrable _ _),
          leg_one, leg_neg_one, (show Odd (m+1) from ⟨k,rfl⟩).neg_one_pow]
        norm_num
      unfold g
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        ((continuous_slope _).intervalIntegrable _ _) (Continuous.intervalIntegrable
          (by fun_prop) _ _), ht, slope_orth (by unfold m; omega : m+1 < n)]
      ring
    have hne (a : ℝ) : ∀ᵐ x : ℝ, x ≠ a := by
      rw [ae_iff]; simp
    have hae : integrand n (m+2) =ᵐ[volume] (fun x => integrand n m x + g x) := by
      filter_upwards [hne 1, hne (-1)] with x h1 h2
      have hn : 1 - x ^ 2 ≠ 0 := by
        intro hz
        have ht := sq_eq_sq_iff_eq_or_eq_neg.mp (show x ^ 2 = 1 ^ 2 by linarith)
        exact ht.elim h1 h2
      unfold integrand g
      rw [show leg (m+2) x = leg m x + (x^2-1) * c * slope (m+1) x by
        unfold c; linarith [leg_step m x]]
      field_simp
      ring
    have hint := hi.add (hc.intervalIntegrable (-1) 1)
    refine ⟨hint.congr_ae (ae_restrict_of_ae hae.symm), ?_⟩
    rw [intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae hae),
      intervalIntegral.integral_add hi (hc.intervalIntegrable _ _), he, hg,
      harmonic_succ (2*k+1), harmonic_succ (2*k)]
    unfold c m
    push_cast
    ring

/-- Lemma 9.1. Exact integral and the logarithmic asymptotic along the even degrees. -/
theorem legendreIntegral :
    (∀ n : ℕ, 0 < n → Even n →
      (∫ x in (-1:ℝ)..1, (1 - leg n x)^2 / (1 - x^2)) = 2 * (harmonic n : ℝ)) ∧
    ((fun n : ℕ => (∫ x in (-1:ℝ)..1, (1 - leg n x)^2 / (1 - x^2)) -
      2 * Real.log n) =O[atTop ⊓ 𝓟 {n | Even n}] fun _ => (1 : ℝ)) := by
  have hi (n : ℕ) (he : Even n) :
      (∫ x in (-1:ℝ)..1, (1 - leg n x)^2 / (1 - x^2)) = 2 * (harmonic n : ℝ) := by
    obtain ⟨k,hk⟩ := he
    rw [← two_mul] at hk
    subst n
    simpa only [integrand, sq] using (even_integral (2*k) k le_rfl).2
  refine ⟨fun n _ => hi n, IsBigO.of_bound 2 ?_⟩
  filter_upwards [mem_inf_of_left (eventually_gt_atTop 0), mem_inf_of_right
    (mem_principal_self {n : ℕ | Even n})] with n hn he
  have h₁ := log_add_one_le_harmonic n
  have h₂ := harmonic_le_one_add_log n
  have h₃ : Real.log n ≤ Real.log ↑(n+1) := Real.log_le_log (by positivity) (by norm_cast; omega)
  rw [hi n he, Real.norm_eq_abs, norm_one]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end AntipodalAffinity
end
