import AntipodalAffinity.Deficit
import AntipodalAffinity.MomentRange

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

variable (P : Measure (Sphere d)) [IsProbabilityMeasure P]

def tv (μ ν : Measure (Sphere d)) : ℝ :=
  let S := (2 : ℝ≥0∞)⁻¹ • (μ + ν)
  (∫ x, |density μ S x - density ν S x| ∂S) / 2

lemma tv_eq : tv P (reversal P) = ∫ x, |bias P x| ∂symmMeasure P := by
  have h : (fun x => |density P (symmMeasure P) x - density (reversal P) (symmMeasure P) x|)
      =ᵐ[symmMeasure P] fun x => 2 * |bias P x| := by
    filter_upwards [density_sum P] with x hx
    rw [show density P (symmMeasure P) x - density (reversal P) (symmMeasure P) x =
        2 * bias P x by unfold bias; linarith, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  change (∫ x, |density P (symmMeasure P) x - density (reversal P) (symmMeasure P) x|
    ∂symmMeasure P) / 2 = _
  rw [integral_congr_ae h, integral_const_mul]
  ring

/-- The TV conclusion in Theorem 5.1, in particular at s = 0. -/
theorem tv_bound : tv P (reversal P) ≤ Real.sqrt (1 - chi P ^ 2) := by
  let a := tv P (reversal P)
  have ha : (∫ x, |bias P x| ∂symmMeasure P) = a := (tv_eq P).symm
  have h : 0 ≤ ∫ x, bias P x ^ 2 - 2 * a * |bias P x| + a ^ 2 ∂symmMeasure P := by
    apply integral_nonneg
    intro x
    simp only [Pi.zero_apply]
    nlinarith [sq_nonneg (|bias P x| - a), sq_abs (bias P x)]
  have hi := (intBias P).abs.const_mul (2 * a)
  rw [integral_add ((intBiasSq P).sub' hi) (integrable_const _), integral_sub (intBiasSq P) hi,
    integral_const_mul, ha, integral_const] at h
  simp at h
  have hv := (exactDeficit P).2.2
  rw [variance, integral_g_sq, ← chi_eq] at hv
  exact (le_abs_self a).trans (by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith))

def sectionError (x : Sphere d) := |proj (q P) x| - radius P
def factor := 1 + ((1 + ceiling P) / radius P) ^ 2
def loss := 2 * ceiling P * (ceiling P - chi P)

/-- Theorem 5.1, exact mean-square stability on the whole fiber. -/
theorem stability :
    (∫ x, err P x + (overlap P x - ceiling P) ^ 2 ∂symmMeasure P) = loss P := by
  rw [integral_add (intErr P) (centered P _).1, error_eq, (centered P _).2, integral_g_sq, loss]
  nlinarith [ceiling_sq P]

private lemma pointwise {s c h g z : ℝ} (hs : 0 < s) (hc : 0 ≤ c)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (he : g ^ 2 = 1 - h ^ 2) (hu : c ^ 2 = 1 - s ^ 2) :
    (|z| - s) ^ 2 ≤ (1 + ((1 + c) / s) ^ 2) * ((h - z) ^ 2 + (g - c) ^ 2) := by
  have hi : (|h| - s) * (|h| + s) = -(g - c) * (g + c) := by
    nlinarith [sq_abs h]
  have hh : |(|h| - s)| ≤ (1 + c) / s * |g - c| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]
    calc
      _ ≤ |(|h| - s)| * (|h| + s) := by gcongr; simp
      _ = |(|h| - s) * (|h| + s)| := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ |h| + s)]
      _ = (g + c) * |g - c| := by rw [hi, abs_mul, abs_neg, abs_of_nonneg (add_nonneg hg hc), mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have ht := (abs_sub_le |z| |h| s).trans (add_le_add (abs_abs_sub_abs_le_abs_sub z h) hh)
  rw [abs_sub_comm z h] at ht
  calc
    _ = |(|z| - s)| ^ 2 := (sq_abs _).symm
    _ ≤ (|h - z| + (1 + c) / s * |g - c|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
    _ ≤ _ := by
      have hsq := sq_nonneg ((1 + c) / s * |h - z| - |g - c|)
      rw [← sq_abs (h-z), ← sq_abs (g-c)]
      nlinarith

lemma sectionSq (hs : 0 < radius P) :
    (∫ x, sectionError P x ^ 2 ∂symmMeasure P) ≤ factor P * loss P := by
  rw [← stability, ← integral_const_mul]
  have hint := intCont (symmMeasure P) (f := fun x => sectionError P x ^ 2)
    (by unfold sectionError; fun_prop)
  apply integral_mono_ae hint (((intErr P).add (centered P (ceiling P)).1).const_mul _)
  filter_upwards [overlap_bounds P, overlap_sq P] with x hx hy
  exact pointwise hs (show 0 ≤ ceiling P from Real.sqrt_nonneg _) hx.1 hx.2 hy
    (by rw [radius_sq, ceiling_sq])

theorem concentration (hs : 0 < radius P) :
    Real.sqrt (∫ x, sectionError P x ^ 2 ∂symmMeasure P) ≤
      Real.sqrt (factor P) * Real.sqrt (loss P) ∧
    ∀ η : ℝ, 0 < η → (symmMeasure P).real {x | η < |sectionError P x|} ≤
      loss P / η ^ 2 * factor P := by
  constructor
  · rw [← Real.sqrt_mul (by unfold factor; positivity)]
    exact Real.sqrt_le_sqrt (sectionSq P hs)
  intro η hη
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun x => sq_nonneg (sectionError P x)))
    (intCont (symmMeasure P) (f := fun x => sectionError P x ^ 2)
      (by unfold sectionError; fun_prop)) (η ^ 2)
  apply le_trans (measureReal_mono (s₂ := {x | η ^ 2 ≤ sectionError P x ^ 2}) ?_)
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm, mul_comm (loss P)]
    exact hm.trans (sectionSq P hs)
  · intro x hx
    change η ^ 2 ≤ sectionError P x ^ 2
    exact sq_le_sq.mpr (by rw [abs_of_pos hη]; exact le_of_lt hx)

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open Topology

lemma tv_singular (P Q : Measure (Sphere d)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : P ⟂ₘ Q) : tv P Q = 1 := by
  let S := (2 : ℝ≥0∞)⁻¹ • (P+Q)
  haveI hs : IsProbabilityMeasure S := by
    constructor
    simp only [S, Measure.smul_apply, smul_eq_mul, Measure.add_apply, measure_univ, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hp : P ≪ S := (Measure.absolutelyContinuous_of_le (show P ≤ P + Q from
    fun s => by rw [Measure.add_apply]; exact le_self_add)).trans
      (Measure.absolutelyContinuous_smul (by norm_num))
  have hq : Q ≪ S := (Measure.absolutelyContinuous_of_le (show Q ≤ P + Q from
    fun s => by rw [Measure.add_apply]; exact le_add_self)).trans
      (Measure.absolutelyContinuous_smul (by norm_num))
  have he : (fun x => |density P S x - density Q S x|) =ᵐ[S]
      fun x => density P S x + density Q S x := by
    apply Measure.smul_absolutelyContinuous.ae_le
    apply ae_add_measure_iff.mpr
    constructor
    · filter_upwards [Measure.rnDeriv_eq_zero_of_mutuallySingular h.symm hp] with x hx
      simp [density, hx, abs_of_nonneg ENNReal.toReal_nonneg]
    · filter_upwards [Measure.rnDeriv_eq_zero_of_mutuallySingular h hq] with x hx
      simp [density, hx, abs_of_nonneg ENNReal.toReal_nonneg]
  have hi (R : Measure (Sphere d)) [IsProbabilityMeasure R] (hr : R ≪ S) :
      Integrable (density R S) S := by
    simpa [density] using (integrable_rnDeriv_smul_iff hr).mpr (integrable_const (1 : ℝ))
  change (∫ x, |density P S x - density Q S x| ∂S) / 2 = 1
  rw [integral_congr_ae he, integral_add (hi P hp) (hi Q hq)]
  unfold density
  rw [Measure.integral_toReal_rnDeriv hp, Measure.integral_toReal_rnDeriv hq]
  norm_num

private lemma midpoint_sqrt (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (Real.sqrt (a*b) + Real.sqrt (c*d))/2 ≤
      Real.sqrt (((1/2)*a+(1-1/2)*c)*((1/2)*b+(1-1/2)*d)) := by
  have h : 2 * Real.sqrt (a*b) * Real.sqrt (c*d) ≤ a*d + c*b := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith only [sq_nonneg (a*d-c*b)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by norm_num; positivity)]
  nlinarith only [h, Real.sq_sqrt (mul_nonneg ha hb), Real.sq_sqrt (mul_nonneg hc hd)]

lemma midpoint_chi (X Y : Measure (Sphere d)) [IsProbabilityMeasure X] [IsProbabilityMeasure Y]
    (fx : Atomic X) (fy : Atomic Y) : (chi X + chi Y)/2 ≤ chi (blend (1/2) X Y) := by
  classical
  obtain ⟨A,hA,gA⟩ := finite_carrier X fx
  obtain ⟨B,hB,gB⟩ := finite_carrier Y fy
  let T := A ∪ B
  have hx : ∀ᵐ x ∂X, x ∈ T := hA.mono fun _ hx => Finset.mem_union_left _ hx
  have hy : ∀ᵐ x ∂Y, x ∈ T := hB.mono fun _ hx => Finset.mem_union_right _ hx
  have gx : ∀ᵐ x ∂reversal X, x ∈ T := gA.mono fun _ hx => Finset.mem_union_left _ hx
  have gy : ∀ᵐ x ∂reversal Y, x ∈ T := gB.mono fun _ hx => Finset.mem_union_right _ hx
  have h1 : (0 : ℝ) ≤ 1/2 := by norm_num
  have h2 : (1/2 : ℝ) ≤ 1 := by norm_num
  haveI := blend_prob h1 h2 X Y
  have hr : ∀ᵐ x ∂reversal (blend (1/2) X Y), x ∈ T := by
    rw [reverse_blend]; exact blend_ae _ _ _ gx gy
  rw [finite_chi _ hx gx, finite_chi _ hy gy, finite_chi _ (blend_ae _ _ _ hx hy) hr,
    ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_le_sum
  intro x _
  rw [blend_mass _ _ h1 h2, blend_mass _ _ h1 h2]
  exact midpoint_sqrt _ _ _ _ measureReal_nonneg measureReal_nonneg
    measureReal_nonneg measureReal_nonneg

section
variable (u v : Sphere d)

def diag (t : ℝ) : Op d := t • outer u.val + (1-t) • outer v.val

lemma diag_eval (t : ℝ) (y z : Space d) :
    ⟪z,diag u v t y⟫ = t * (proj y u * proj z u) + (1-t) * (proj y v * proj z v) := by
  simp only [diag, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
    real_inner_smul_right, outer_eval, proj]

lemma diag_exists (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ X, Represents X (t • u.val) (diag u v t) ∧ Atomic X := by
  apply atomic_of_block
  · intro B
    have h (x : Sphere d) : ∑ i, proj (B i) x * proj (B i) x = 1 := by
      simpa [proj, Real.norm_eq_abs, sq] using B.sum_sq_norm_inner_right x.val
    simp_rw [diag_eval]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h, h]
    ring
  constructor
  · intro y z
    rw [real_inner_comm, diag_eval, diag_eval, mul_comm (proj y u), mul_comm (proj y v)]
  · intro a y
    rw [diag_eval, real_inner_smul_right]
    unfold proj
    nlinarith only [mul_nonneg ht.1.le (sq_nonneg (a + ⟪y,u.val⟫)),
      mul_nonneg (sub_nonneg.mpr ht.2.le) (add_nonneg (sq_nonneg a) (sq_nonneg ⟪y,v.val⟫))]

lemma diag_score (ho : ⟪u.val,v.val⟫ = 0) (t : ℝ)
    {X : Measure (Sphere d)} [IsProbabilityMeasure X]
    (hX : Represents X (t • u.val) (diag u v t)) :
    score X = t ∧ (chi X = ceiling X → ∀ᵐ x ∂X, proj u.val x ^ 2 = t) := by
  obtain ⟨_,hb,hm⟩ := hX
  have hx : moment X u.val = mean X := by
    rw [hm, hb]
    simp [diag, outer, real_inner_self_eq_norm_sq, real_inner_comm u.val v.val, ho]
  have he : score X = t := by
    unfold score
    rw [← hx]
    rw [← symmetric X, moment_q, hb, real_inner_smul_left, real_inner_self_eq_norm_sq, unit_norm]
    ring
  refine ⟨he, fun h => ?_⟩
  have hi := secondSq X (u.val - q X)
  rw [map_sub, hx, moment_q, sub_self, inner_zero_right] at hi
  have hg := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
    (intCont X ((continuous_proj _).pow 2))).mp hi
  filter_upwards [hg, (ac_symm X).ae_le ((equality_iff X).mp h)] with x h1 h2
  have h3 : proj u.val x = proj (q X) x := by
    have hh := sq_eq_zero_iff.mp (show proj (u.val - q X) x ^ 2 = 0 from h1)
    simpa [proj, inner_sub_left, sub_eq_zero] using hh
  rw [h3, ← sq_abs, h2.2, radius_sq, he]

end

lemma perturbed (u v : Sphere 3) (ho : ⟪u.val,v.val⟫ = 0)
    (a : ℝ) (ha : 0 < a) (ha' : a < 1/2) :
    ∃ P, Represents P ((1/2 : ℝ) • u.val) (diag u v (1/2)) ∧
    (Real.sqrt (1-(1/2+a)) + Real.sqrt (1-(1/2-a)))/2 ≤ chi P ∧
    ∀ᵐ x ∂P, proj u.val x ^ 2 ≠ 1/2 := by
  have ex (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      ∃ X, Represents X (t • u.val) (diag u v t) ∧ Atomic X ∧
        chi X = Real.sqrt (1-t) ∧ ∀ᵐ x ∂X, proj u.val x ^ 2 = t := by
    obtain ⟨Q,⟨hQ,hb,hm⟩,_⟩ := diag_exists u v t ht
    obtain ⟨X,hX,hf,he⟩ := upper_atom Q
    haveI := hX.choose
    have hh : chi X = ceiling X := he.trans (same_ceiling Q hX).symm
    rw [hb,hm] at hX
    obtain ⟨h1,h2⟩ := diag_score u v ho _ hX
    exact ⟨X,hX,hf,by rw [hh,ceiling,h1],h2 hh⟩
  obtain ⟨X,⟨hX,hb,hm⟩,fx,ex',ax⟩ := ex (1/2+a) ⟨by linarith,by linarith⟩
  obtain ⟨Y,⟨hY,hb',hm'⟩,fy,ey,ay⟩ := ex (1/2-a) ⟨by linarith,by linarith⟩
  have h1 : (0:ℝ) ≤ 1/2 := by norm_num
  have h2 : (1/2:ℝ) ≤ 1 := by norm_num
  haveI := blend_prob h1 h2 X Y
  refine ⟨blend (1/2) X Y, represents_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro w
    rw [blend_int h1 h2 _ _ (continuous_proj w), first, first, hb, hb']
    simp only [real_inner_smul_right]; ring
  · intro w z
    rw [blend_int h1 h2 _ _ ((continuous_proj w).mul (continuous_proj z)), second, second, hm, hm']
    simp only [diag_eval]; ring
  · rw [← ex', ← ey]
    exact midpoint_chi X Y fx fy
  · exact blend_ae _ _ _ (ax.mono fun x h => by linarith) (ay.mono fun x h => by linarith)

/-- Proposition 5.2. All members of the sequence are singular to every
maximizer on a single nontrivial fiber. -/
theorem tvInstability :
    ∃ (Q : Measure (Sphere 3)) (_ : IsProbabilityMeasure Q) (P : ℕ → Measure (Sphere 3)),
      0 < radius Q ∧ radius Q < 1 ∧
      (∀ j, Represents (P j) (mean Q) (moment Q)) ∧
      Tendsto (fun j => chi (P j)) atTop (𝓝 (ceiling Q)) ∧
      ∀ j R, Represents R (mean Q) (moment Q) → chi R = ceiling Q → tv (P j) R = 1 := by
  let B := EuclideanSpace.basisFun (Fin 3) ℝ
  let u : Sphere 3 := ⟨B 0, by simp [B.norm_eq_one]⟩
  let v : Sphere 3 := ⟨B 1, by simp [B.norm_eq_one]⟩
  have ho : ⟪u.val, v.val⟫ = 0 := B.orthonormal.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1)
  obtain ⟨Q,hQ,_⟩ := diag_exists u v (1/2) ⟨by norm_num,by norm_num⟩
  haveI := hQ.choose
  have hs := (diag_score u v ho _ hQ).1
  obtain ⟨_,hb,hm⟩ := hQ
  let a := fun j : ℕ => (1 / ((j:ℝ)+1)) / 4
  have ha (j) : 0 < a j := by unfold a; positivity
  have ha' (j) : a j < 1/2 := by
    unfold a
    have h : 1 / ((j:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simp)
    linarith
  choose P hp hl hn using fun j => perturbed u v ho (a j) (ha j) (ha' j)
  have hp' (j) : Represents (P j) (mean Q) (moment Q) := by rw [hb, hm]; exact hp j
  refine ⟨Q, inferInstance, P, ?_, ?_, hp', ?_, ?_⟩
  · rw [radius, hs]; positivity
  · nlinarith [radius_sq Q]
  · have ht : Tendsto a atTop (𝓝 0) := by
      simpa [a] using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (4:ℝ)
    have hlow : Tendsto (fun j => (Real.sqrt (1-(1/2+a j)) + Real.sqrt (1-(1/2-a j)))/2)
        atTop (𝓝 (ceiling Q)) := by
      have hc : Tendsto (fun j : ℕ => (1/2:ℝ)) atTop (𝓝 (1/2)) := tendsto_const_nhds
      have h1 : Tendsto (fun j : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      rw [ceiling, hs]
      simpa [add_self_div_two] using (((h1.sub (hc.add ht)).sqrt).add
        ((h1.sub (hc.sub ht)).sqrt)).div_const 2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds hl
    intro j
    haveI := (hp j).choose
    exact (upper (P j)).trans_eq (same_ceiling Q (hp' j))
  · intro j R hR he
    haveI := (hp j).choose
    haveI := hR.choose
    have hh := he.trans (same_ceiling Q hR).symm
    rw [hb,hm] at hR
    have hr := (diag_score u v ho _ hR).2 hh
    apply tv_singular
    refine ⟨{x | proj u.val x ^ 2 = 1/2},
      (isClosed_eq ((continuous_proj _).pow 2) continuous_const).measurableSet, ?_, ae_iff.mp hr⟩
    simpa only [ae_iff, not_not] using hn j

end AntipodalAffinity
end
