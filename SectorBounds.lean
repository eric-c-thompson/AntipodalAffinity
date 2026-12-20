import AntipodalAffinity.Recovery
import AntipodalAffinity.Polar
import AntipodalAffinity.Separation

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open Real
open scoped Topology

def nextEven (N : ℕ) := N + 2 - N%2

lemma nextEven_spec (N : ℕ) : N < nextEven N ∧ Even (nextEven N) ∧
    ∀ j, N < j → Even j → nextEven N ≤ j := by
  unfold nextEven
  simp only [Nat.even_iff]
  refine ⟨by omega,by omega,?_⟩
  intro j hj hje
  omega

lemma sector_radial (n : ℕ) :
    (∫ z in (-1:ℝ)..1, (1-z^2) * slope n z ^ 2) = 2 * eig n / (2*n+1:ℝ) := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -1) (b := 1)
    (u := leg n) (v := flux n) (u' := slope n) (v' := fun z => eig n * leg n z)
    (fun x _ => (leg_diff n x).1) (fun x _ => (leg_diff n x).2)
    ((continuous_slope n).intervalIntegrable _ _)
    ((continuous_const.mul (continuous_leg n)).intervalIntegrable _ _)
  have hh (x) : (1-x^2)*slope n x^2 = -(slope n x * flux n x) := by unfold flux; ring
  simp_rw [mul_left_comm (leg n _) (eig n),intervalIntegral.integral_const_mul] at h
  rw [show flux n 1 = 0 by simp [flux],show flux n (-1) = 0 by simp [flux]] at h
  simp_rw [hh,intervalIntegral.integral_neg]
  rw [show -(∫ z in (-1:ℝ)..1, slope n z * flux n z) =
    eig n * (∫ z in (-1:ℝ)..1, leg n z * leg n z) by linarith]
  apply (eq_div_iff (by positivity)).mpr
  linear_combination eig n * leg_norm n

/-- The explicit right-hand expression in Theorem 9.2. -/
def sectorCost (N : ℕ) :=
  π^2 / 8 * (2 * eig (nextEven N) / (2*(nextEven N:ℝ)+1) +
    2 * (nextOdd N:ℝ)^2 * (harmonic (nextEven N):ℝ))

lemma sector_integrals (N : ℕ) :
    let n := nextEven N
    π^2 / 8 * ((∫ z in (-1:ℝ)..1, (1-z^2)*slope n z^2) +
      (nextOdd N:ℝ)^2 * (∫ z in (-1:ℝ)..1, (1-leg n z)^2/(1-z^2))) =
      sectorCost N := by
  obtain ⟨h,k,_⟩ := nextEven_spec N
  dsimp only
  rw [sector_radial,legendreIntegral.1 _ (by omega) k,sectorCost]
  ring

private lemma cutoff_ratio (f : ℕ → ℕ) (h : ∀ i, i < f i) (k : ∀ i, f i ≤ i+2) :
    Tendsto (fun i : ℕ => (f i:ℝ)/i) atTop (𝓝 1) := by
  have h0 := (tendsto_const_nhds (x := (2:ℝ))).div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun i : ℕ => 1 + (2:ℝ)/i) atTop (𝓝 1) by
      simpa using h0.const_add 1)
  · filter_upwards [eventually_gt_atTop 0] with i hi
    exact (one_le_div (by positivity)).mpr (by exact_mod_cast (h i).le)
  · filter_upwards [eventually_gt_atTop 0] with i hi
    have hh : (f i:ℝ) ≤ i+2 := by exact_mod_cast k i
    field_simp
    linarith

private lemma even_ratio : Tendsto (fun i : ℕ => (nextEven i:ℝ)/i) atTop (𝓝 1) :=
  cutoff_ratio _ (fun i => (nextEven_spec i).1) (by unfold nextEven; intro i; omega)

private lemma harmonic_ratio :
    Tendsto (fun i : ℕ => (harmonic (nextEven i):ℝ)/log i) atTop (𝓝 1) := by
  have ht : Tendsto (fun i : ℕ => log (i:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu := ((even_ratio.log (by norm_num)).const_add 1).div_atTop ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun i : ℕ => 1 + (1 + log ((nextEven i:ℝ)/i))/log i) atTop (𝓝 1) by
      simpa using hu.const_add 1)
  · filter_upwards [eventually_gt_atTop 1] with i hi
    have hp : 1 < (i:ℝ) := by exact_mod_cast hi
    apply (one_le_div (log_pos hp)).mpr
    exact (Real.log_le_log (by linarith) (by exact_mod_cast
      (show i ≤ nextEven i + 1 by have := (nextEven_spec i).1; omega))).trans
        (log_add_one_le_harmonic _)
  · filter_upwards [eventually_gt_atTop 1] with i hi
    have hp : 1 < (i:ℝ) := by exact_mod_cast hi
    have hn : 0 < (nextEven i:ℝ) := by exact_mod_cast (Nat.zero_le i).trans_lt (nextEven_spec i).1
    rw [log_div hn.ne' (by linarith)]
    have hlog := log_pos hp
    field_simp
    linarith [harmonic_le_one_add_log (nextEven i)]


/-- The coefficient of the explicit comparison expression. -/
theorem sector_asymptotic :
    Tendsto (fun i : ℕ => sectorCost i / ((i:ℝ)^2 * log i)) atTop (𝓝 (π^2/4)) := by
  have ho := cutoff_ratio nextOdd (fun i => (nextOdd_spec i).1)
    (by unfold nextOdd; intro i; omega)
  have ht : Tendsto (fun i : ℕ => log (i:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun i : ℕ => (2 * eig (nextEven i) / (2*(nextEven i:ℝ)+1)) /
      ((i:ℝ)^2 * log i)) atTop (𝓝 0) := by
    have ht' := even_ratio.div_atTop ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun i : ℕ => 2*((nextEven i:ℝ)/i/log i)) atTop (𝓝 0) by
        simpa using ht'.const_mul 2)
    · filter_upwards [eventually_gt_atTop 1] with i hi
      have hl := log_pos (show (1:ℝ) < i by exact_mod_cast hi)
      unfold eig
      positivity
    · filter_upwards [eventually_gt_atTop 1] with i hi
      have hp : (1:ℝ) < i := by exact_mod_cast hi
      have hl := log_pos hp
      have hk : 0 < (nextEven i:ℝ) := by exact_mod_cast (Nat.zero_le i).trans_lt (nextEven_spec i).1
      unfold eig
      field_simp
      nlinarith
  have hh := (hu.add (((ho.pow 2).const_mul 2).mul harmonic_ratio)).const_mul (π^2/8)
  convert hh using 1
  · ext i
    unfold sectorCost
    simp only [div_eq_mul_inv,mul_inv_rev, mul_pow,inv_pow]
    ring_nf
  · ring_nf

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open Real
open scoped Topology

/-- The polynomial quotient (1-Pₙ(z))/(1-z²) in even degrees. -/
def cofactor : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | n+2,z => cofactor n z + (1/(n+1:ℝ)+1/(n+2:ℝ))*slope (n+1) z

@[fun_prop] lemma cofactor_cont (n : ℕ) : Continuous (cofactor n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_const
  | more n h _ => exact h.add (continuous_const.mul (continuous_slope _))

lemma cofactor_eq {n : ℕ} (h : Even n) (z : ℝ) :
    (1-z^2)*cofactor n z = 1-leg n z := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cofactor]
  | one => simp at h
  | more n ih _ =>
    rw [cofactor]
    have he : Even n := by rw [Nat.even_iff] at *;omega
    linear_combination ih he + leg_step n z

def radAmp (n : ℕ) (t : ℝ) := π*(1-leg n (cos t))
def radSlope (n : ℕ) (t : ℝ) := π*sin t*slope n (cos t)
def radDiv (n : ℕ) (t : ℝ) := π*sin t*cofactor n (cos t)

@[fun_prop] lemma amp_cont (n) : Continuous (radAmp n) := by unfold radAmp;fun_prop
@[fun_prop] lemma radSlope_cont (n) : Continuous (radSlope n) := by unfold radSlope;fun_prop
@[fun_prop] lemma radDiv_cont (n) : Continuous (radDiv n) := by unfold radDiv;fun_prop

lemma radDiv_eq {n : ℕ} (hn : Even n) (t : ℝ) :
    radDiv n t * sin t = radAmp n t := by
  unfold radDiv radAmp
  rw [← cofactor_eq hn,show 1-cos t^2 = sin t^2 by linarith [sin_sq_add_cos_sq t]]
  ring

lemma radAmp_diff (n : ℕ) (t : ℝ) : HasDerivAt (radAmp n) (radSlope n t) t := by
  convert ((((leg_diff n (cos t)).1.comp t (hasDerivAt_cos t)).const_sub 1).const_mul π)
    using 1
  unfold radSlope;ring

def piece (n m : ℕ) (t u : ℝ) := radAmp n t * sin (m*u)
def field (n m : ℕ) (t u : ℝ) :=
  (radSlope n t * sin (m*u)) • merid t u +
  (radDiv n t * (m*cos (m*u))) • east u

@[fun_prop] lemma piece_cont {α : Type} [TopologicalSpace α] {f g : α → ℝ}
    (n m : ℕ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => piece n m (f x) (g x)) := by unfold piece;fun_prop

@[fun_prop] lemma field_cont {α : Type} [TopologicalSpace α] {f g : α → ℝ}
    (n m : ℕ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => field n m (f x) (g x)) := by unfold field;fun_prop

lemma theta_polar {t : ℝ} (ht : t ∈ Icc 0 π) (u : ℝ) : theta (polar t u) = t := by
  rw [theta,pole_proj,polar_val,point,xyz2,arccos_cos ht.1 ht.2]

lemma angle_polar {t : ℝ} (ht : t ∈ Icc 0 π) (hs : sin t ≠ 0) (u : ℝ) (m : ℕ) :
    let v := azimuth (polar t u)
    cos v = cos u ∧ sin v = sin u ∧ cos (m*v) = cos (m*u) ∧ sin (m*v) = sin (m*u) := by
  let v := azimuth (polar t u)
  have h : point t v = point t u := by
    have he := polar_back (polar t u)
    rw [theta_polar ht] at he
    exact congrArg Subtype.val he
  have hc : cos v = cos u := mul_left_cancel₀ hs (by
    simpa [point] using congrArg (fun x : V => x 0) h)
  have hs' : sin v = sin u := mul_left_cancel₀ hs (by
    simpa [point] using congrArg (fun x : V => x 1) h)
  refine ⟨hc,hs',?_⟩
  change cos (m*v) = _ ∧ sin (m*v) = _
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Nat.cast_succ,add_mul,one_mul,sin_add,cos_add,ih.1,ih.2,hc,hs',and_self]

def sector (n m : ℕ) (x : X) :=
  if 0 < sin (m*azimuth x) then piece n m (theta x) (azimuth x) else 0
def sectorGrad (n m : ℕ) (x : X) :=
  if 0 < sin (m*azimuth x) then field n m (theta x) (azimuth x) else 0

lemma sector_data {n : ℕ} (hn : Even n) (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 π) (u : ℝ) :
    sector n m (polar t u) = (if 0 < sin (m*u) then piece n m t u else 0) ∧
    sectorGrad n m (polar t u) = (if 0 < sin (m*u) then field n m t u else 0) := by
  unfold sector sectorGrad
  rw [theta_polar ht]
  by_cases hs : sin t = 0
  · simp [piece,field,← radDiv_eq hn,radDiv,radSlope,hs]
  obtain ⟨h1,h2,h3,h4⟩ := angle_polar ht hs u m
  simp only [piece,field,merid,east,h1,h2,h3,h4,and_self]

@[fun_prop] lemma sector_meas (n m : ℕ) : Measurable (sector n m) := by
  unfold sector
  have hs : MeasurableSet {x : X | 0 < sin (m * azimuth x)} :=
    measurableSet_lt measurable_const (continuous_sin.measurable.comp
      (measurable_const.mul azimuth_meas))
  refine Measurable.ite hs ?_ measurable_const
  have hc : Continuous (Function.uncurry (piece n m)) := piece_cont n m continuous_fst continuous_snd
  have he := hc.measurable.comp (theta_cont.measurable.prodMk azimuth_meas)
  simp only [Function.comp_def,Function.uncurry] at he
  exact he

@[fun_prop] lemma sectorGrad_meas (n m : ℕ) : Measurable (sectorGrad n m) := by
  unfold sectorGrad
  have hs : MeasurableSet {x : X | 0 < sin (m * azimuth x)} :=
    measurableSet_lt measurable_const (continuous_sin.measurable.comp
      (measurable_const.mul azimuth_meas))
  refine Measurable.ite hs ?_ measurable_const
  have hc : Continuous (Function.uncurry (field n m)) := field_cont n m continuous_fst continuous_snd
  have he := hc.measurable.comp (theta_cont.measurable.prodMk azimuth_meas)
  simp only [Function.comp_def,Function.uncurry] at he
  exact he
end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open Real

section
variable (n m : ℕ) (v : V) (φ : V → ℝ)

private def dt (t u : ℝ) :=
  ((radSlope n t * sin (m*u) * sin t + piece n m t u * cos t) * ⟪merid t u,v⟫ +
    piece n m t u * sin t * ⟪-point t u,v⟫) * φ (point t u) +
    piece n m t u * sin t * ⟪merid t u,v⟫ * fderiv ℝ φ (point t u) (merid t u)

private def du (t u : ℝ) :=
  (radAmp n t * (m*cos (m*u)) * ⟪east u,v⟫ + piece n m t u * ⟪inward u,v⟫) *
    φ (point t u) +
    piece n m t u * ⟪east u,v⟫ * fderiv ℝ φ (point t u) (sin t • east u)

private def residual (t u : ℝ) :=
  ⟪field n m t u,v⟫ * φ (point t u) -
  piece n m t u * (2*proj v (polar t u)*φ (point t u) -
    fderiv ℝ φ (point t u) (tangent v (polar t u)))

private lemma sector_identity (hn : Even n) (t u : ℝ) :
    residual n m v φ t u * sin t = dt n m v φ t u + du n m v φ t u := by
  have h := frame_div v t u
  have hp : ⟪point t u,v⟫ = proj v (polar t u) := real_inner_comm _ _
  unfold residual dt du field
  rw [frame_decomp,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    inner_neg_left,hp,map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  linear_combination -(piece n m t u * φ (point t u))*h +
    ((m:ℝ)*cos (m*u)*⟪east u,v⟫*φ (point t u))*radDiv_eq hn t

private lemma dt_int (hφ : ContDiff ℝ 1 φ) (u : ℝ) :
    (∫ t in (0:ℝ)..π, dt n m v φ t u) = 0 := by
  let F t := piece n m t u * sin t * ⟪merid t u,v⟫ * φ (point t u)
  have hd (t) : HasDerivAt F (dt n m v φ t u) t := by
    have hp : HasDerivAt (fun s => piece n m s u) (radSlope n t * sin (m*u)) t :=
      (radAmp_diff n t).mul_const _
    have ha := ((merid_t t u).inner ℝ (hasDerivAt_const t v))
    simp only [inner_zero_right,zero_add] at ha
    exact ((hp.fun_mul (hasDerivAt_sin t)).fun_mul ha).fun_mul
      (((hφ.differentiable le_rfl _).hasFDerivAt).comp_hasDerivAt t (point_t t u))
  have hc := hφ.continuous
  have hh := hφ.continuous_fderiv le_rfl
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by unfold dt;fun_prop) _ _)]
  simp [F]

private lemma du_int (hm : 0 < m) (hφ : ContDiff ℝ 1 φ) (t : ℝ) (j) :
    (∫ u in startArc m j..endArc m j, du n m v φ t u) = 0 := by
  let F u := piece n m t u * ⟪east u,v⟫ * φ (point t u)
  have hd (u) : HasDerivAt F (du n m v φ t u) u := by
    have hp : HasDerivAt (piece n m t) (radAmp n t * (m*cos (m*u))) u := by
      unfold piece
      simpa only [mul_one,mul_comm (cos _)] using
        (((hasDerivAt_id' u).const_mul (m:ℝ)).sin.const_mul (radAmp n t))
    have ha := ((east_u u).inner ℝ (hasDerivAt_const u v))
    simp only [inner_zero_right,zero_add] at ha
    exact (hp.fun_mul ha).fun_mul
      (((hφ.differentiable le_rfl _).hasFDerivAt).comp_hasDerivAt u (point_u t u))
  have hc := hφ.continuous
  have hh := hφ.continuous_fderiv le_rfl
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by unfold du;fun_prop) _ _)]
  have he : sin ((j:ℝ)*(2*π)) = 0 := by simpa using sin_add_nat_mul_two_pi 0 j
  simp [F,piece,end_mul hm,start_mul hm,sin_add_nat_mul_two_pi,he]

end

/-- The piecewise formula is in H¹, including the poles and all interfaces. -/
lemma sector_sobolev {n m : ℕ} (hn : Even n) (hm : 0 < m) :
    Sobolev (sector n m) (sectorGrad n m) := by
  have hp : MemLp (sector n m) 2 uniform := by
    obtain ⟨C,hC⟩ := wedge_bound (F := piece n m) (m := m)
      (piece_cont n m continuous_fst continuous_snd)
      (fun t ht u => (sector_data hn m t ht u).1)
    exact MemLp.of_bound (sector_meas _ _).aestronglyMeasurable C (Eventually.of_forall hC)
  have hg : MemLp (sectorGrad n m) 2 uniform := by
    obtain ⟨C,hC⟩ := wedge_bound (F := field n m) (m := m)
      (field_cont n m continuous_fst continuous_snd)
      (fun t ht u => (sector_data hn m t ht u).2)
    exact MemLp.of_bound (sectorGrad_meas _ _).aestronglyMeasurable C (Eventually.of_forall hC)
  refine ⟨hp,hg,Eventually.of_forall fun x => ?_,?_⟩
  · obtain ⟨u,hu⟩ := polar_onto x
    have ht : arccos (proj north.val x) ∈ Icc 0 π := ⟨arccos_nonneg _,arccos_le_pi _⟩
    generalize arccos (proj north.val x) = t at hu ht
    rw [← hu,(sector_data hn m t ht u).2]
    obtain ⟨_,_,_,h1,h2⟩ := frame_orth t u
    split <;> simp [field,inner_add_left,real_inner_smul_left,h1,h2]
  intro v φ hφ
  have hc := hφ.continuous
  have hd := hφ.continuous_fderiv le_rfl
  let E (x : X) := 2*proj v x*φ x.val - fderiv ℝ φ x.val (tangent v x)
  have hE : Continuous E := by unfold E;fun_prop
  let f (x : X) := ⟪sectorGrad n m x,v⟫ * φ x.val - sector n m x * E x
  have hf : Measurable f := by unfold f;fun_prop
  have hr : Continuous (Function.uncurry (residual n m v φ)) := by
    unfold Function.uncurry residual;fun_prop
  have hi := wedge_polar hm hf hr (by
    intro t ht u
    unfold f E residual
    rw [(sector_data hn m t ht u).1,(sector_data hn m t ht u).2,polar_val]
    split <;> simp)
  have hh : patches m (residual n m v φ) = 0 := by
    apply patches_zero hm _ _ (sector_identity n m v φ hn)
      (dt_int n m v φ hφ) (du_int n m v φ hm hφ)
    · unfold Function.uncurry dt;fun_prop
    · unfold Function.uncurry du;fun_prop
  rw [hh] at hi
  have hz := (mul_eq_zero.mp hi).resolve_left (by positivity)
  unfold f at hz
  have h1 : MemLp (fun x : X => φ x.val) 2 uniform := lpCont (hc.comp continuous_subtype_val)
  rw [integral_sub (f := fun x => ⟪sectorGrad n m x,v⟫ * φ x.val) (g := fun x => sector n m x * E x)
    ((hg.inner_const (𝕜 := ℝ) v).integrable_mul h1)
    (hp.integrable_mul (lpCont hE))] at hz
  exact sub_eq_zero.mp hz

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open Real

lemma wedge_sine {m : ℕ} (hm : 0 < m) :
    wedges m (fun u => sin (m*u)) = 2 := by
  have hp : (0:ℝ) < m := by positivity
  have he (j : ℕ) : (∫ u in startArc m j..endArc m j, sin (m*u)) = 2/m := by
    rw [intervalIntegral.integral_comp_mul_left sin hp.ne',start_mul hm,end_mul hm,integral_sin,
      cos_nat_mul_two_pi,cos_add_nat_mul_two_pi,cos_pi,smul_eq_mul]
    ring
  unfold wedges
  simp_rw [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp

lemma wedge_squares {m : ℕ} (hm : 0 < m) :
    wedges m (fun u => sin (m*u)^2) = π/2 ∧ wedges m (fun u => cos (m*u)^2) = π/2 := by
  have hp : (0:ℝ) < m := by positivity
  have h0 : wedges m (fun u => cos (m*u)^2 - sin (m*u)^2) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    let F u := sin (m*u) * cos (m*u) / m
    have hd (u) : HasDerivAt F (cos (m*u)^2 - sin (m*u)^2) u := by
      have h := (hasDerivAt_id' u).const_mul (m:ℝ)
      convert (h.sin.fun_mul h.cos).div_const (m:ℝ) using 1
      field_simp;ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have he : sin ((j:ℝ)*(2*π)) = 0 := by simpa using sin_add_nat_mul_two_pi 0 j
    simp [F,start_mul hm,end_mul hm,sin_add_nat_mul_two_pi,he]
  have h1 : wedges m (fun _ => 1) = π := by
    simp [wedges,intervalIntegral.integral_const,endArc]
    field_simp
  have h2 := wedges_add m (show Continuous (fun u => sin (m*u)^2) by fun_prop)
    (show Continuous (fun u => cos (m*u)^2) by fun_prop)
  simp only [sin_sq_add_cos_sq,h1] at h2
  simp_rw [sub_eq_add_neg,← neg_one_mul (sin _ ^ 2)] at h0
  rw [wedges_add _ (by fun_prop) (by fun_prop),wedges_mul] at h0
  constructor <;> linarith

lemma field_square (n m : ℕ) (t u : ℝ) :
    ‖field n m t u‖^2 = (radSlope n t)^2 * sin (m*u)^2 +
      ((radDiv n t)^2 * (m:ℝ)^2) * cos (m*u)^2 := by
  obtain ⟨ha,hb,hc,_⟩ := frame_orth t u
  rw [real_inner_self_eq_norm_sq] at ha hb
  rw [field,norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,
    real_inner_smul_right,hc,mul_pow _ ‖_‖,mul_pow _ ‖_‖,ha,hb,Real.norm_eq_abs,
    Real.norm_eq_abs,sq_abs,sq_abs]
  ring

lemma sector_energy_integral {n m : ℕ} (hn : Even n) (hm : 0 < m) :
    4*π*energy (sectorGrad n m) =
      ∫ t in (0:ℝ)..π, ((radSlope n t)^2 * (π/2) +
        ((radDiv n t)^2 * (m:ℝ)^2) * (π/2)) * sin t := by
  let F (t u : ℝ) := ‖field n m t u‖^2
  have hp := wedge_polar (f := fun x => ‖sectorGrad n m x‖^2) (F := F) hm
    (by fun_prop) (by unfold Function.uncurry F; fun_prop) (by
      intro t ht u
      dsimp only
      rw [(sector_data hn m t ht u).2]
      split <;> simp [F])
  refine hp.trans (intervalIntegral.integral_congr ?_)
  intro t _
  have hh : wedges m (F t) = radSlope n t ^ 2 * (π/2) + (radDiv n t ^ 2 * (m:ℝ)^2) * (π/2) := by
    rw [show F t = _ from funext (field_square n m t),wedges_add _ (by fun_prop) (by fun_prop),
      wedges_mul,wedges_mul,(wedge_squares hm).1,(wedge_squares hm).2]
  exact congrArg (· * sin t) hh

/-- Exact cost of the prescribed positive-sector density. -/
theorem sector_energy (N : ℕ) :
    energy (sectorGrad (nextEven N) (nextOdd N)) = sectorCost N := by
  let n := nextEven N
  let m := nextOdd N
  have hn : Even n := (nextEven_spec N).2.1
  have hm : 0 < m := (Nat.zero_le _).trans_lt (nextOdd_spec N).1
  let f (z : ℝ) := (1-z^2)*slope n z^2
  let g (z : ℝ) := (1-z^2)*cofactor n z^2
  have hf : Continuous f := by unfold f;fun_prop
  have hg : Continuous g := by unfold g;fun_prop
  have he (z : ℝ) : (1-leg n z)^2/(1-z^2) = g z := by
    rw [← cofactor_eq hn]
    unfold g
    by_cases h : 1-z^2 = 0
    · simp [h]
    field_simp
  have hx (t : ℝ) :
      (radSlope n t ^ 2 * (π/2) + (radDiv n t ^ 2 * (m:ℝ)^2) * (π/2)) * sin t =
      (π^3/2) * (f (cos t)*sin t + (m:ℝ)^2 * (g (cos t)*sin t)) := by
    unfold radSlope radDiv f g
    rw [show 1-cos t^2 = sin t^2 by linarith [sin_sq_add_cos_sq t]]
    ring
  have hh := sector_energy_integral hn hm
  simp_rw [hx] at hh
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,← cos_substitute hf,← cos_substitute hg] at hh
  have hv := sector_integrals N
  change π^2 / 8 * ((∫ z in (-1:ℝ)..1, f z) +
    (m:ℝ)^2 * (∫ z in (-1:ℝ)..1, (1-leg n z)^2/(1-z^2))) = sectorCost N at hv
  simp_rw [he] at hv
  apply mul_left_cancel₀ (by positivity : (4:ℝ)*π ≠ 0)
  rw [← hv]
  change 4*π*energy (sectorGrad n m) = _
  rw [hh];ring

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open Real

def oscillation (m : ℕ) (u : ℝ) := π * max (sin (m*u)) 0 - 1

@[fun_prop] lemma osc_cont (m) : Continuous (oscillation m) := by unfold oscillation;fun_prop

lemma osc_mean {m : ℕ} (hm : 0 < m) :
    (∫ u in (0:ℝ)..2*π, oscillation m u) = 0 := by
  have hc : Continuous (fun u : ℝ => max (sin (m*u)) 0) := by fun_prop
  have hi := wedge_split (g := fun u => sin (m*u)) hm
    (fun _ _ => hc.intervalIntegrable _ _) (by
      intro u
      split
      next h => exact max_eq_left h.le
      next h => exact max_eq_right (le_of_not_gt h))
  rw [wedge_sine hm] at hi
  unfold oscillation
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (intervalIntegrable_const (c := (1:ℝ))),intervalIntegral.integral_const_mul,hi,intervalIntegral.integral_const]
  simp;ring

lemma osc_shift {m : ℕ} (hm : 0 < m) (u : ℝ) :
    oscillation m (u + stepAngle m) = oscillation m u ∧
    oscillation m (u + -stepAngle m) = oscillation m u := by
  have hh : m * stepAngle m = 2*π := by unfold stepAngle;field_simp
  simp [oscillation,mul_add,hh,sin_add]

private lemma shifted_zero {m : ℕ} (hm : 0 < m) {d : ℤ}
    (hd : d ≠ 0) (hk : d.natAbs < m) {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f (2*π))
    (he : ∀ u s, f (u+s) + f (u + -s) = 2*cos (d*s)*f u) :
    (∫ u in (0:ℝ)..2*π, oscillation m u * f u) = 0 := by
  let F u := oscillation m u * f u
  have hc : Continuous F := by unfold F;fun_prop
  have hper : Function.Periodic F (2*π) := by
    intro u
    simp only [F,oscillation,mul_add,sin_add_nat_mul_two_pi,hp _]
  let s := stepAngle m
  have hs (u) : F (u+s)+F (u + -s) = (2*cos (d*s))*F u := by
    unfold F
    rw [(osc_shift hm u).1,(osc_shift hm u).2,← mul_add,he];ring
  have hh := congrArg (fun q : ℝ → ℝ => ∫ t in (0:ℝ)..2*π, q t) (funext hs)
  dsimp only at hh
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    cycle_shift hc hper,cycle_shift hc hper,intervalIntegral.integral_const_mul] at hh
  have hz : cos (d*s) ≠ 1 := by
    have hs' : 0 ≤ stepAngle m := by unfold stepAngle;positivity
    have hx := step_zero (by omega : 0 < d.natAbs) hk
    rwa [Int.cast_natAbs,Int.cast_abs,← abs_of_nonneg hs',← abs_mul,cos_abs] at hx
  exact (mul_eq_zero.mp (show (cos (d*s)-1)*(∫ t in (0:ℝ)..2*π, F t) = 0 by
    linarith)).resolve_left (sub_ne_zero.mpr hz)

private def cancelled (f : ℝ → ℝ) (d : ℤ) :=
  (∫ u in (0:ℝ)..2*π, f u * cos (d*u)) = 0 ∧
  (∫ u in (0:ℝ)..2*π, f u * sin (d*u)) = 0

private lemma base_cancel {m : ℕ} (hm : 0 < m) {d : ℤ} (hk : d.natAbs < m) :
    cancelled (oscillation m) d := by
  by_cases hd : d = 0
  · subst d; simp [cancelled,osc_mean hm]
  constructor
  · apply shifted_zero hm hd hk (by fun_prop)
    · intro t; simp [mul_add,cos_add_int_mul_two_pi]
    · intro t s; simp only [mul_add,mul_neg,cos_add,cos_neg,sin_neg];ring
  · apply shifted_zero hm hd hk (by fun_prop)
    · intro t; simp [mul_add,sin_add_int_mul_two_pi]
    · intro t s; simp only [mul_add,mul_neg,sin_add,cos_neg,sin_neg];ring

private lemma cancel_pair {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h1 : (∫ u in (0:ℝ)..2*π, f u) = 0) (h2 : (∫ u in (0:ℝ)..2*π, g u) = 0)
    (r : ℝ) (he : ∀ u, 2*h u = f u + r*g u) :
    (∫ u in (0:ℝ)..2*π, h u) = 0 := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [he]
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _)
    ((continuous_const.mul hg).intervalIntegrable _ _),intervalIntegral.integral_const_mul,h1,h2]
  ring

private lemma step_cancel {f : ℝ → ℝ} (hf : Continuous f) (d : ℤ)
    (h : cancelled f (d+1)) (k : cancelled f (d-1)) :
    cancelled (fun u => f u*cos u) d ∧ cancelled (fun u => f u*sin u) d := by
  constructor <;> constructor
  · exact cancel_pair (by fun_prop) (by fun_prop) h.1 k.1 1 (by
      intro u;push_cast;rw [add_mul,sub_mul,one_mul,cos_add,cos_sub];ring)
  · exact cancel_pair (by fun_prop) (by fun_prop) h.2 k.2 1 (by
      intro u;push_cast;rw [add_mul,sub_mul,one_mul,sin_add,sin_sub];ring)
  · exact cancel_pair (by fun_prop) (by fun_prop) h.2 k.2 (-1) (by
      intro u;push_cast;rw [add_mul,sub_mul,one_mul,sin_add,sin_sub];ring)
  · exact cancel_pair (by fun_prop) (by fun_prop) k.1 h.1 (-1) (by
      intro u;push_cast;rw [add_mul,sub_mul,one_mul,cos_add,cos_sub];ring)

lemma angular_cancel {m i j : ℕ} (h : i+j < m) :
    (∫ u in (0:ℝ)..2*π, oscillation m u*cos u^i*sin u^j) = 0 := by
  have hi (k : ℕ) (d : ℤ) (hk : k+d.natAbs < m) :
      cancelled (fun u => oscillation m u * cos u ^ k) d := by
    induction k generalizing d with
    | zero => simpa using base_cancel (d := d) (by omega : 0 < m) (by omega)
    | succ k ih =>
      simp only [pow_succ,← mul_assoc]
      exact (step_cancel (by fun_prop) d (ih _ (by omega)) (ih _ (by omega))).1
  have hj (k : ℕ) (d : ℤ) (hk : i+k+d.natAbs < m) :
      cancelled (fun u => oscillation m u * cos u ^ i * sin u ^ k) d := by
    induction k generalizing d with
    | zero => simpa using hi i d (by omega)
    | succ k ih =>
      simp only [pow_succ,← mul_assoc]
      exact (step_cancel (by fun_prop) d (ih _ (by omega)) (ih _ (by omega))).2
  simpa using (hj j 0 (by simp [h])).1

lemma sector_monomial {N n m : ℕ} (hn : Even n) (hm : N < m) (k : Exponent N) :
    (∫ x, sector n m x * mon k x ∂uniform) =
    ∫ x, (1-mode n north x) * mon k x ∂uniform := by
  let f (x : X) := (sector n m x - (1-mode n north x)) * mon k x
  have hf : Measurable f := by unfold f;fun_prop
  have hc : Continuous (fun x => (1-mode n north x)*mon k x) := by fun_prop
  obtain ⟨C,hC⟩ := wedge_bound (F := fun t u => piece n m t u * mon k (polar t u)) (m := m)
    (f := fun x => sector n m x*mon k x) (by unfold Function.uncurry; fun_prop) (by
      intro t ht u
      dsimp only; rw [(sector_data hn m t ht u).1];split <;> simp)
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hb : ∃ R, ∀ x, ‖f x‖ ≤ R := by
    refine ⟨C+D,fun x => ?_⟩
    rw [show f x = _ from sub_mul _ _ _]
    exact (norm_sub_le _ _).trans (add_le_add (hC x) (hD x (mem_univ _)))
  have hv := polar_average hf hb (continuous_const (y := (0:ℝ))) (by
    intro t ht
    let i := (k.val 0).val
    let j := (k.val 1).val
    let r := (k.val 2).val
    let A := (1-leg n (cos t))*sin t^i*sin t^j*cos t^r
    have hh : i+j < m := by
      have hh := k.property; rw [Fin.sum_univ_three] at hh
      unfold i j;omega
    have hx (u) : f (polar t u) = A * (oscillation m u * cos u^i * sin u^j) := by
      unfold f A oscillation mode mon i j r
      rw [(sector_data hn m t ht u).1,pole_proj,polar_val,point,xyz2,Fin.prod_univ_three,
        xyz0,xyz1,xyz2,mul_pow,mul_pow]
      unfold piece radAmp
      split
      next h => rw [max_eq_left h.le];ring
      next h => rw [max_eq_right (le_of_not_gt h)];ring
    simp_rw [hx,intervalIntegral.integral_const_mul,angular_cancel hh,mul_zero])
  simp only [zero_mul,intervalIntegral.integral_zero] at hv
  have hz := (mul_eq_zero.mp hv).resolve_left (by positivity)
  have hi := Integrable.of_bound (μ := uniform)
    (f := fun x => sector n m x * mon k x) (by fun_prop) C (Eventually.of_forall hC)
  unfold f at hz
  simp_rw [sub_mul (sector n m _)] at hz
  rw [integral_sub hi (intCont _ hc)] at hz
  exact sub_eq_zero.mp hz

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open Real
open scoped Topology

lemma sector_formula {n : ℕ} (hn : Even n) (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 π) (u : ℝ) :
    sector n m (polar t u) = π*(1-leg n (cos t))*max (sin (m*u)) 0 := by
  rw [(sector_data hn m t ht u).1]
  split
  next h => rw [max_eq_left h.le];rfl
  next h => rw [max_eq_right (le_of_not_gt h),mul_zero]

lemma sector_nn {n : ℕ} (hn : Even n) (m : ℕ) (x : X) : 0 ≤ sector n m x := by
  obtain ⟨u,hx⟩ := polar_onto x
  have ht : arccos (proj north.val x) ∈ Icc 0 π := ⟨arccos_nonneg _,arccos_le_pi _⟩
  generalize arccos (proj north.val x) = t at hx ht
  rw [← hx,sector_formula hn m ht]
  exact mul_nonneg (mul_nonneg pi_pos.le (sub_nonneg.mpr
    ((le_abs_self _).trans (leg_unit n (abs_cos_le_one t))))) (le_max_right _ _)

lemma sector_sep {n m : ℕ} (hn : Even n) (hm : Odd m) (x : X) :
    sector n m x * sector n m (antipode x) = 0 := by
  obtain ⟨u,hx⟩ := polar_onto x
  have ht : arccos (proj north.val x) ∈ Icc 0 π := ⟨arccos_nonneg _,arccos_le_pi _⟩
  generalize arccos (proj north.val x) = t at hx ht
  have ht' : π-t ∈ Icc (0:ℝ) π := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have he : antipode (polar t u) = polar (π-t) (u+π) := by
    apply Subtype.ext; apply xyz_ext <;> simp [point,cos_pi_sub,sin_pi_sub]
  rw [← hx,he,sector_formula hn m ht,sector_formula hn m ht',mul_add,sin_add_nat_mul_pi,
    hm.neg_one_pow,neg_one_mul]
  rcases le_total (sin (m*u)) 0 with hh|hh
  · rw [max_eq_right hh,mul_zero,zero_mul]
  · rw [max_eq_right (neg_nonpos.mpr hh),mul_zero,mul_zero]

lemma sector_test {N n m : ℕ} (he : Even n) (hn : N < n) (hm : N < m)
    {f : X → ℝ} (hf : f ∈ polys N) :
    (∫ x, sector n m x * f x ∂uniform) = ∫ x, f x ∂uniform := by
  have hp := (sector_sobolev he ((Nat.zero_le _).trans_lt hm)).lp
  have hi {q} (hq : q ∈ polys N) : Integrable (fun x => sector n m x * q x) uniform :=
    hp.integrable_mul (lpCont (poly_cont hq))
  induction hf using Submodule.span_induction with
  | mem p h =>
    obtain ⟨k,rfl⟩ := h
    rw [sector_monomial he hm k]
    simp only [sub_mul,one_mul]
    rw [integral_sub (intCont _ (continuous_mon k))
      (intCont _ (show Continuous (fun x => mode n north x*mon k x) by fun_prop)),
      orth_moments hn north (Submodule.subset_span ⟨k,rfl⟩),sub_zero]
  | zero => simp
  | add p q h k ih ik =>
    simp only [Pi.add_apply,mul_add]
    rw [integral_add (hi h) (hi k),integral_add (intCont _ (poly_cont h))
      (intCont _ (poly_cont k)),ih,ik]
  | smul r p _ ih =>
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (sector _ _ _) r,
      integral_const_mul,ih]

/-- The explicit upper competitor in Theorem 9.2. -/
theorem sector_witness (N : ℕ) :
    let p := sector (nextEven N) (nextOdd N)
    let g := sectorGrad (nextEven N) (nextOdd N)
    (∀ x, 0 ≤ p x) ∧ Admissible N p g ∧ chi (areaLaw p) = 0 ∧ energy g = sectorCost N := by
  intro p g
  obtain ⟨hn,he,_⟩ := nextEven_spec N
  obtain ⟨hm,ho,_⟩ := nextOdd_spec N
  have hp : ∀ x, 0 ≤ p x := sector_nn he _
  have hi : (∫ x, p x ∂uniform) = 1 := by
    simpa using sector_test he hn hm (uni_proj north (uni_const N 1))
  have hq : Measurable p := sector_meas _ _
  refine ⟨hp,⟨sector_sobolev he ((Nat.zero_le N).trans_lt hm),Eventually.of_forall hp,hi,?_⟩,
    ?_,sector_energy _⟩
  · intro f hf
    rw [areaLaw_int hq hp]
    exact sector_test he hn hm hf
  · rw [chi_areaLaw hq hp hi]
    simp only [p,sector_sep he ho,Real.sqrt_zero,integral_zero]

/-- Theorem 9.2. Both bounds at every order and the stated asymptotic. -/
theorem sectorBounds :
    (∀ N, 2*lambdaStar N ≤ sepEnergy N ∧ sepEnergy N ≤ sectorCost N) ∧
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ᶠ N : ℕ in atTop,
      2*lambdaStar N ≤ sepEnergy N ∧ sepEnergy N ≤ (π^2/4+r N)*N^2*log N := by
  have h (N) : 2*lambdaStar N ≤ sepEnergy N ∧ sepEnergy N ≤ sectorCost N := by
    obtain ⟨_,ha,hz,he⟩ := sector_witness N
    have hb : BddBelow (sepSet N) := by
      refine ⟨2*lambdaStar N,?_⟩
      rintro E ⟨p,g,hp,h0,rfl⟩
      exact sep_admissible hp h0
    exact ⟨separationLower N,csInf_le hb ⟨_,_,ha,hz,he⟩⟩
  refine ⟨h,fun i => sectorCost i / ((i:ℝ)^2*log i) - π^2/4,?_,?_⟩
  · have hr := sector_asymptotic.sub_const (π^2/4 : ℝ)
    rw [sub_self] at hr
    exact hr
  filter_upwards [eventually_gt_atTop 1] with N hN
  have hp := log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  refine ⟨(h N).1,(h N).2.trans ?_⟩
  dsimp only
  rw [add_sub_cancel, mul_assoc, div_mul_cancel₀ _ (by positivity)]

end AntipodalAffinity
end
