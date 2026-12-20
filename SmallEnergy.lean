import AntipodalAffinity.Recovery

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

/-- Density, weak gradient and exact moment constraints in Sections 7 and 9. -/
structure Admissible (N : ℕ) (p : X → ℝ) (g : X → V) : Prop where
  sob : Sobolev p g
  nn : ∀ᵐ x ∂uniform, 0 ≤ p x
  mass : (∫ x, p x ∂uniform) = 1
  matchU : Matches N (areaLaw p)

def losses (N : ℕ) (E : ℝ) : Set ℝ :=
  {d | ∃ p g, Admissible N p g ∧ energy g ≤ E ∧ 1 - chi (areaLaw p) = d}

def D (N : ℕ) (E : ℝ) := sSup (losses N E)

lemma losses_bdd (N E) : BddAbove (losses N E) := by
  refine ⟨1,?_⟩
  rintro _ ⟨p,g,h,_,rfl⟩
  exact (le_min_iff.mp (recovery N h.sob h.nn h.mass h.matchU).1).1

def pert (n : ℕ) (a : X) (t : ℝ) (x : X) := 1 + t * mode n a x
def pertGrad (n : ℕ) (a : X) (t : ℝ) (x : X) := t • modeGrad n a x

@[fun_prop] lemma pert_cont (n a t) : Continuous (pert n a t) := by unfold pert; fun_prop

lemma pert_energy (n : ℕ) (a : X) (t : ℝ) :
    energy (pertGrad n a t) = t^2 * eig n / (2*n+1:ℝ) := by
  simp only [energy,pertGrad,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,integral_const_mul]
  apply (eq_div_iff (by positivity)).mpr
  change t^2 * energy (modeGrad n a) * _ = _
  rw [mul_assoc,mul_comm (energy _),mode_energy]

lemma pert_nn (n : ℕ) (a : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x) :
    0 ≤ pert n a t x := by
  unfold pert
  nlinarith [(abs_le.mp (mode_unit n a x)).1,ht.1,ht.2]

lemma pert_mass {n : ℕ} (hn : 0 < n) (a : X) (t : ℝ) :
    (∫ x, pert n a t x ∂uniform) = 1 := by
  unfold pert
  rw [integral_add (integrable_const _) ((intCont _ (mode_cont _ _)).const_mul _),
    integral_const_mul,mode_mean hn]; simp

lemma pert_ok {N n : ℕ} (hn : N < n) (a : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Admissible N (pert n a t) (pertGrad n a t) := by
  refine ⟨?_,Eventually.of_forall (pert_nn _ _ ht),pert_mass (by omega) _ _,?_⟩
  · let l := innerSL ℝ a.val
    let f := leg n ∘ l
    have hf : ContDiff ℝ 1 f := (leg_smooth n).1.comp l.contDiff
    apply sobolev_of_extension (F := fun y => 1+t*f y)
      (contDiff_const.add (contDiff_const.mul hf)) (continuous_const.smul (modeGrad_cont n a))
    intro x v
    have hd : HasFDerivAt f (slope n (l x.val) • l) x.val :=
      (leg_diff n (l x.val)).1.comp_hasFDerivAt _ l.hasFDerivAt
    have he := ((hd.const_mul t).const_add 1).fderiv
    rw [he]
    dsimp only [pertGrad]
    rw [real_inner_smul_left,modeGrad,real_inner_smul_left]
    change t * (slope n _ * _) = t * (slope n (proj a.val x) * ⟪a.val,tangent v x⟫)
    simp only [tangent,inner_sub_left,inner_sub_right,real_inner_smul_right,real_inner_smul_left,
      real_inner_comm v x.val,proj]
    ring
  · intro f hf
    rw [areaLaw_int (pert_cont _ _ _).measurable (pert_nn _ _ ht)]
    simp only [pert,smul_eq_mul,add_mul,one_mul,mul_assoc]
    rw [integral_add (intCont _ (poly_cont hf))
      ((intCont _ ((mode_cont _ _).mul (poly_cont hf))).const_mul _),
      integral_const_mul,orth_moments hn a hf,mul_zero,add_zero]


lemma trial_loss (n : ℕ) (hn : Odd n) (a : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t^2 / (2*(2*n+1:ℝ)) ≤ 1-chi (areaLaw (pert n a t)) ∧
    (0 < t → t^2 / (2*(2*n+1:ℝ)) < 1-chi (areaLaw (pert n a t))) := by
  let h x := (t * mode n a x)^2
  let f x := 1 - Real.sqrt (1-h x) - h x/2
  have hc : Continuous f := by unfold f h; fun_prop
  have hle (x) : h x ≤ 1 := by
    have hb : |t * mode n a x| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact mul_le_one₀ ht.2 (abs_nonneg _) (mode_unit _ _ _)
    unfold h; nlinarith [sq_abs (t*mode n a x),abs_nonneg (t*mode n a x)]
  have he (x) : f x = (1-Real.sqrt (1-h x))^2/2 := by
    unfold f
    linarith [Real.sq_sqrt (sub_nonneg.mpr (hle x))]
  have hnn : 0 ≤ f := fun x => (he x).symm ▸ div_nonneg (sq_nonneg _) (by norm_num)
  have hpos : 0 < n := by rw [Nat.odd_iff] at hn; omega
  have eq : (∫ x, f x ∂uniform) =
      1-chi (areaLaw (pert n a t)) - t^2 / (2*(2*n+1:ℝ)) := by
    rw [chi_areaLaw (pert_cont _ _ _).measurable (pert_nn _ _ ht) (pert_mass hpos a t)]
    have hh (x) : pert n a t x * pert n a t (antipode x) = 1-h x := by
      rw [pert,pert,mode_reverse,hn.neg_one_pow]
      unfold h; ring
    simp_rw [hh]
    have hh' : Continuous h := by unfold h; fun_prop
    have hu : Continuous (fun x => Real.sqrt (1-h x)) := (continuous_const.sub hh').sqrt
    unfold f
    rw [integral_sub (intCont _ (continuous_const.sub hu)) ((intCont _ hh').div_const _),
      integral_sub (integrable_const _) (intCont _ hu),integral_div]
    have hi : (∫ x, h x ∂uniform) = t^2 / (2*n+1:ℝ) := by
      simp only [h,mul_pow,integral_const_mul]
      apply (eq_div_iff (by positivity)).mpr
      rw [mul_assoc,mul_comm (∫ _, _ ∂_),mode_norm,mul_one]
    rw [hi,div_div,mul_comm _ (2:ℝ)]
    simp
  constructor
  · exact sub_nonneg.mp (eq ▸ integral_nonneg hnn)
  intro ht'
  have hne : f a ≠ 0 := by
    rw [he]
    have h' : h a = t^2 := by simp [h,mode,proj,real_inner_self_eq_norm_sq]
    have hlt : Real.sqrt (1-h a) < 1 := by
      rw [Real.sqrt_lt' (by norm_num)]
      rw [h']; nlinarith
    exact (half_pos (sq_pos_of_pos (sub_pos.mpr hlt))).ne'
  exact sub_pos.mp (eq ▸ integral_pos_of_integrable_nonneg_nonzero hc (intCont _ hc) hnn hne)


lemma trial_witness (N : ℕ) {E : ℝ} (he : 0 ≤ E)
    (hb : E ≤ eig (nextOdd N)/(2*nextOdd N+1:ℝ)) :
    ∃ p g, Admissible N p g ∧ energy g = E ∧
      E/(2*eig (nextOdd N)) ≤ 1-chi (areaLaw p) ∧
      (0 < E → E/(2*eig (nextOdd N)) < 1-chi (areaLaw p)) ∧
      (E < eig (nextOdd N)/(2*nextOdd N+1:ℝ) → ∀ x, 0 < p x) := by
  let n := nextOdd N
  obtain ⟨hn,ho,_⟩ := nextOdd_spec N
  have hl : 0 < eig n := eig_pos (lt_of_le_of_lt (Nat.zero_le _) hn)
  obtain ⟨a,_⟩ := (Eventually.of_forall (fun _ : X => True.intro) : ∀ᵐ _ ∂uniform, True).exists
  let t := Real.sqrt (E*(2*n+1:ℝ) / eig n)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht' : t^2 = E*(2*n+1:ℝ) / eig n := Real.sq_sqrt (by positivity)
  have h1 : t ∈ Icc (0:ℝ) 1 := by
    have h2 := (le_div_iff₀ (show 0 < (2*n+1:ℝ) by positivity)).mp hb
    have h3 := (div_le_iff₀ hl).mpr (show E*(2*n+1:ℝ) ≤ 1*eig n by simpa using h2)
    exact ⟨ht,by nlinarith⟩
  have h2 := trial_loss n ho a h1
  have h3 : t^2/(2*(2*n+1:ℝ)) = E/(2*eig n) := by rw [ht']; field_simp
  rw [h3] at h2
  refine ⟨_,_,pert_ok hn a h1,?_,h2.1,fun hh => h2.2 (by unfold t; positivity),?_⟩
  · change energy (pertGrad n a t) = E
    rw [pert_energy,ht']; field_simp
  · intro hh x
    have h4 := (lt_div_iff₀ (show 0 < (2*n+1:ℝ) by positivity)).mp hh
    have h5 := (div_lt_iff₀ hl).mpr (show E*(2*n+1:ℝ) < 1*eig n by simpa using h4)
    have h6 : t < 1 := by nlinarith
    change 0 < 1 + t*mode n a x
    nlinarith [(abs_le.mp (mode_unit n a x)).1]

lemma losses_nonempty (N : ℕ) {E : ℝ} (he : 0 ≤ E) :
    (losses N E).Nonempty := by
  have hl := eig_pos (lt_of_le_of_lt (Nat.zero_le _) (nextOdd_spec N).1)
  obtain ⟨p,g,h,hh,_⟩ := trial_witness N (E := 0) le_rfl (by positivity)
  exact ⟨_,p,g,h,hh.trans_le he,rfl⟩

/-- Theorem 7.2, exact lower threshold and strict failure of the global linear bound. -/
theorem D_lower (N : ℕ) {E : ℝ} (he : 0 ≤ E)
    (hb : E ≤ eig (nextOdd N)/(2*nextOdd N+1:ℝ)) :
    E/(2*eig (nextOdd N)) ≤ D N E ∧
      (0 < E → E/(2*eig (nextOdd N)) < D N E) := by
  obtain ⟨p,g,h,hg,hl,hs,_⟩ := trial_witness N he hb
  have h' : 1-chi (areaLaw p) ≤ D N E :=
    le_csSup (losses_bdd _ _) ⟨p,g,h,hg.le,rfl⟩
  exact ⟨hl.trans h',fun hh => (hs hh).trans_le h'⟩

lemma D_upper (N : ℕ) {E : ℝ} (he : 0 ≤ E) :
    D N E ≤ C₀ * (E / eig (N+1)) := by
  apply csSup_le (losses_nonempty N he)
  rintro _ ⟨p,g,h,hg,rfl⟩
  have h1 := (recovery N h.sob h.nn h.mass h.matchU).1
  exact (le_min_iff.mp (le_min_iff.mp h1).2).2.trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg
      (eig_pos (Nat.succ_pos N)).le) (by unfold C₀; positivity))


open Asymptotics

/-- Theorem 7.2 at a fixed positive energy budget. -/
theorem recovery_order (E : ℝ) (he : 0 < E) :
    (fun n : ℕ => D n E) =Θ[atTop] (fun n : ℕ => 1/(n:ℝ)^2) := by
  have h : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) ∧
      E/(24*(n:ℝ)^2) ≤ D n E ∧ D n E ≤ C₀ * (E/(n:ℝ)^2) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*E)),
      eventually_ge_atTop 1] with n hn hn'
    have h0 : (1:ℝ) ≤ n := by exact_mod_cast hn'
    have h1 : (n:ℝ) < nextOdd n := by exact_mod_cast (nextOdd_spec n).1
    have h2 : (nextOdd n:ℝ) ≤ n+2 := by
      exact_mod_cast (show nextOdd n ≤ n+2 by unfold nextOdd; omega)
    change 2*E ≤ (n:ℝ) at hn
    have h3 : E ≤ eig (nextOdd n)/(2*nextOdd n+1:ℝ) := by
      apply (le_div_iff₀ (by positivity)).mpr
      unfold eig; nlinarith
    refine ⟨by linarith,le_trans ?_ (D_lower _ he.le h3).1,(D_upper n he.le).trans ?_⟩
    · apply div_le_div_of_nonneg_left he.le (mul_pos (by norm_num)
        (eig_pos (lt_of_le_of_lt (Nat.zero_le _) (nextOdd_spec n).1)))
      unfold eig
      nlinarith [mul_le_mul h2 (add_le_add_left h2 1) (by positivity) (by positivity)]
    · apply mul_le_mul_of_nonneg_left _ (by unfold C₀; positivity)
      apply div_le_div_of_nonneg_left he.le (by positivity)
      unfold eig; push_cast; nlinarith
  constructor
  · refine isBigO_iff.mpr ⟨C₀*E,?_⟩
    filter_upwards [h] with n hn
    have hp := hn.1
    rw [Real.norm_of_nonneg ((by positivity : 0 ≤ E/(24*(n:ℝ)^2)).trans hn.2.1),
      Real.norm_of_nonneg (by positivity : 0 ≤ 1/(n:ℝ)^2)]
    exact hn.2.2.trans_eq (by ring)
  · refine isBigO_iff.mpr ⟨24/E,?_⟩
    filter_upwards [h] with n hn
    have hp := hn.1
    rw [Real.norm_of_nonneg ((by positivity : 0 ≤ E/(24*(n:ℝ)^2)).trans hn.2.1),
      Real.norm_of_nonneg (by positivity : 0 ≤ 1/(n:ℝ)^2)]
    exact le_trans (le_of_eq (by field_simp))
      (mul_le_mul_of_nonneg_left hn.2.1 (show 0 ≤ 24/E by positivity))

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open Module

def band (L : ℕ) := Submodule.span ℝ
  {p : ScalarL2 | ∃ n ≤ L, ∃ a : X, p = Y n a}

def monVector {L} (k : Exponent L) : ScalarL2 :=
  toH ⟨mon k,continuous_mon k⟩

lemma band_le (L : ℕ) : band L ≤ Submodule.span ℝ (range (monVector (L := L))) := by
  let B := Submodule.span ℝ (range (monVector (L := L)))
  have h {f : X → ℝ} (hf : f ∈ polys L) : toH ⟨f,poly_cont hf⟩ ∈ B := by
    induction hf using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨k,rfl⟩ := hp
      exact Submodule.subset_span ⟨k,rfl⟩
    | zero => exact (show toH 0 ∈ B by simp)
    | add p q hp hq h k =>
      exact (show toH (⟨p,poly_cont hp⟩ + ⟨q,poly_cont hq⟩) ∈ B by
        rw [map_add]; exact B.add_mem h k)
    | smul r p hp h =>
      exact (show toH (r • (⟨p,poly_cont hp⟩ : C(X,ℝ))) ∈ B by
        rw [map_smul]; exact B.smul_mem r h)
  apply Submodule.span_le.mpr
  rintro _ ⟨n,hn,a,rfl⟩
  rw [← mode_image]
  exact h (uni_proj a (uni_mono hn (uni_leg n)))

instance band_finite (L) : FiniteDimensional ℝ (band L) := by
  haveI := Module.Finite.span_of_finite ℝ (finite_range (monVector (L := L)))
  exact FiniteDimensional.of_injective (Submodule.inclusion (band_le L))
    (Submodule.inclusion_injective _)

lemma band_dim (L : ℕ) : finrank ℝ (band L) ≤ (L+1)^3 := by
  classical
  haveI := Module.Finite.span_of_finite ℝ (finite_range (monVector (L := L)))
  refine le_trans (Submodule.finrank_mono (band_le L)) ?_
  refine le_trans (finrank_span_le_card _) ?_
  rw [Set.toFinset_card]
  apply le_trans (Fintype.card_range_le _)
  apply le_trans (Fintype.card_subtype_le _)
  simp

lemma band_orth {L i : ℕ} (hi : L < i) (a : X) {p : ScalarL2} (hp : p ∈ band L) :
    ⟪p,Y i a⟫ = 0 := by
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨k,hk,b,rfl⟩ := h
    exact mode_disjoint (hk.trans_lt hi).ne b a
  | zero => simp
  | add _ _ _ _ h k => rw [inner_add_left,h,k,zero_add]
  | smul r _ _ h => rw [real_inner_smul_left,h,mul_zero]

lemma band_rep {L : ℕ} {p : ScalarL2} (hp : p ∈ band L) :
    ∃ f : C(X,ℝ), toH f = p ∧ ∀ R : V ≃ₗᵢ[ℝ] V,
      toH (f.comp ⟨turn R,turn_cont R⟩) ∈ band L := by
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨n,hn,a,rfl⟩ := h
    refine ⟨obsMode n a,mode_image _ _,fun R => ?_⟩
    have he : (obsMode n a).comp ⟨turn R,turn_cont R⟩ = obsMode n (turn R.symm a) := by
      ext x
      change leg n ⟪a.val,R x.val⟫ = leg n ⟪R.symm a.val,x.val⟫
      rw [← R.inner_map_map (R.symm _),R.apply_symm_apply]
    rw [he,mode_image]
    exact Submodule.subset_span ⟨n,hn,_,rfl⟩
  | zero => exact ⟨0,map_zero _,fun R => by simp⟩
  | add p q _ _ h k =>
    obtain ⟨f,rfl,hf⟩ := h
    obtain ⟨g,rfl,hg⟩ := k
    refine ⟨f+g,map_add _ _ _,fun R => ?_⟩
    change toH (f.comp ⟨turn R,turn_cont R⟩ + g.comp ⟨turn R,turn_cont R⟩) ∈ band L
    rw [map_add]
    exact (band L).add_mem (hf R) (hg R)
  | smul r p _ h =>
    obtain ⟨f,rfl,hf⟩ := h
    refine ⟨r • f,map_smul _ _ _,fun R => ?_⟩
    change toH (r • f.comp ⟨turn R,turn_cont R⟩) ∈ band L
    rw [map_smul]
    exact (band L).smul_mem r (hf R)

lemma toH_norm (f : C(X,ℝ)) : ‖toH f‖^2 = ∫ x, f x^2 ∂uniform := by
  have he : toH f = (lpCont f.continuous).toLp _ := by
    apply Lp.ext
    exact (ContinuousMap.coeFn_toLp uniform _).trans (lpCont f.continuous).coeFn_toLp.symm
  rw [he,square_norm]


lemma band_point (L : ℕ) : ∃ x : X, ∀ f : C(X,ℝ), toH f ∈ band L →
    f x ^ 2 ≤ ‖toH f‖^2 * (L+1:ℝ)^3 := by
  let d := finrank ℝ (band L)
  let B := stdOrthonormalBasis ℝ (band L)
  choose b hb _ using fun i : Fin d => band_rep (B i).property
  have hint (i : Fin d) : Integrable (fun x => b i x ^ 2) uniform :=
    intCont _ ((b i).continuous.pow _)
  obtain ⟨x,hx⟩ := exists_le_integral (integrable_finset_sum Finset.univ (fun i _ => hint i))
  change ∑ i, b i x ^ 2 ≤ ∫ y, ∑ i, b i y^2 ∂uniform at hx
  have he (i : Fin d) : (∫ y, b i y^2 ∂uniform) = 1 := by
    rw [← toH_norm,hb]
    change ‖B i‖^2 = 1
    rw [B.orthonormal.1]; norm_num
  rw [integral_finset_sum _ fun i _ => hint i] at hx
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hx
  refine ⟨x,fun f hf => ?_⟩
  let p : band L := ⟨toH f,hf⟩
  have h1 : f = ∑ i, (B.repr p i) • b i := by
    apply (ContinuousMap.toLp_injective uniform (𝕜 := ℝ) (p := 2))
    change toH f = toH _
    rw [map_sum]
    have ht := congrArg Subtype.val (B.sum_repr p)
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower] at ht
    simp only [map_smul,hb]
    exact ht.symm
  have h2 : f x = ∑ i, B.repr p i * b i x := by
    simpa [ContinuousMap.sum_apply] using congrArg (fun g : C(X,ℝ) => g x) h1
  have h3 : (∑ i, B.repr p i ^ 2) = ‖toH f‖^2 := by
    simpa [p,Real.norm_eq_abs] using (EuclideanSpace.norm_sq_eq (B.repr p)).symm
  rw [h2]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [h3]
  exact mul_le_mul_of_nonneg_left (hx.trans (by exact_mod_cast band_dim L)) (sq_nonneg _)

lemma band_uniform {L : ℕ} {p : ScalarL2} (hp : p ∈ band L) :
    ∃ f : C(X,ℝ), toH f = p ∧ ∀ y, f y ^ 2 ≤ ‖p‖^2 * (L+1:ℝ)^3 := by
  obtain ⟨x,hx⟩ := band_point L
  obtain ⟨f,rfl,hf⟩ := band_rep hp
  refine ⟨f,rfl,fun y => ?_⟩
  let R := (Submodule.span ℝ {x.val-y.val})ᗮ.reflection
  have h : turn R x = y :=
    Subtype.ext (Submodule.reflection_sub (by simp : ‖x.val‖ = ‖y.val‖))
  have h' := hx _ (hf R)
  rw [toH_norm] at h' ⊢
  have hh := integral_map (turn_cont R).measurable.aemeasurable
    (μ := uniform) (f.continuous.pow 2).aestronglyMeasurable
  rw [turn_area] at hh
  rw [hh,← h]
  exact h'

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

/-- Control of the nonlinear remainder using a bounded low-degree part
and the squared L² error in the complementary degrees. -/
lemma pair_remainder {p q u v M : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : |u| ≤ M) (hv : |v| ≤ M) :
    (p+q)/2 - Real.sqrt (p*q) - ((p-q)/2)^2/2 ≤
      2*M*((p-1)^2 + (q-1)^2) + 8*((p-1-u)^2+(q-1-v)^2) := by
  let e := (p+q)/2
  let o := (p-q)/2
  let g := Real.sqrt (p*q)
  have hm := (abs_nonneg _).trans hu
  have hh : g^2 = p*q := Real.sq_sqrt (mul_nonneg hp hq)
  have hx : 0 ≤ g := Real.sqrt_nonneg _
  have hl : 0 ≤ e-g := by unfold e; nlinarith [sq_nonneg (p-q)]
  have h1 : e-g ≤ (p-1)^2+(q-1)^2 := by
    have hb := pointwise (e := e) (o := o) (by unfold e o; exact abs_le.mpr ⟨by linarith,by linarith⟩)
    have heq : e^2-o^2 = p*q := by unfold e o; ring
    rw [pairLoss,heq] at hb
    have hc : C₀ ≤ 2 := by
      unfold C₀; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    refine hb.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_)
    unfold e o; ring
  have h2 : e-g-o^2/2 = (e-g)*(1-(e+g)/2) := by
    unfold e o; linarith
  change e-g-o^2/2 ≤ _
  have h3 : 0 ≤ 2*M*((p-1)^2+(q-1)^2) := by positivity
  have h4 : 0 ≤ 8*((p-1-u)^2+(q-1-v)^2) := by positivity
  by_cases ha : |p-1| ≤ 2*M ∧ |q-1| ≤ 2*M
  · have hlp := (abs_le.mp ha.1).1
    have hlq := (abs_le.mp ha.2).1
    have hlg : 1-2*M ≤ g := by
      rcases le_total (1-2*M) 0 with h|h
      · linarith
      have h' := mul_le_mul (show 1-2*M ≤ p by linarith)
        (show 1-2*M ≤ q by linarith) h hp
      nlinarith
    rw [h2]
    calc
      _ ≤ (e-g)*(2*M) := mul_le_mul_of_nonneg_left (by unfold e; linarith) hl
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h1 hm]
  · have he (a b : ℝ) (h : |b| ≤ M) : a^2 ≤ 2*(a-b)^2 + 2*M^2 := by
      nlinarith [sq_abs b,abs_nonneg b,sq_nonneg (a-2*b)]
    have h5 : M^2 ≤ (p-1-u)^2+(q-1-v)^2 := by
      push Not at ha
      by_cases h : |p-1| ≤ 2*M
      · rcases lt_abs.mp (ha h) with h'|h' <;>
          nlinarith [(abs_le.mp hv).1,(abs_le.mp hv).2,sq_nonneg (p-1-u)]
      · rcases lt_abs.mp (lt_of_not_ge h) with h'|h' <;>
          nlinarith [(abs_le.mp hu).1,(abs_le.mp hu).2,sq_nonneg (q-1-v)]
    nlinarith [he (p-1) u hu,he (q-1) v hv,sq_nonneg o]


lemma sq_int {u : X → ℝ} (h : MemLp u 2 uniform) :
    Integrable (fun x => u x^2) uniform := by
  simpa only [Pi.mul_def,sq] using h.integrable_mul h

lemma sym_sq {u : X → ℝ} (h : MemLp u 2 uniform) :
    Integrable (fun x => u x ^ 2 + u (antipode x) ^ 2) uniform ∧
    (∫ x, u x ^ 2 + u (antipode x) ^ 2 ∂uniform) = 2 * ∫ x, u x ^ 2 ∂uniform := by
  have hr : MemLp (fun x => u (antipode x)) 2 uniform := h.comp_measurePreserving
    (show MeasurePreserving antipode uniform uniform from
      ⟨continuous_antipode.measurable,uniform_reverse⟩)
  refine ⟨(sq_int h).add (sq_int hr),?_⟩
  rw [integral_add (sq_int h) (sq_int hr),reversal_integral (fun x => u x^2),two_mul]

lemma loss_remainder {p : X → ℝ} (hp : MemLp p 2 uniform)
    (hme : Measurable p) (hn : ∀ x, 0 ≤ p x) (hi : (∫ x, p x ∂uniform) = 1)
    (f : C(X,ℝ)) {M : ℝ} (hb : ∀ x, |f x| ≤ M) :
    1-chi (areaLaw p) ≤ (∫ x, oddPart p x^2 ∂uniform)/2 +
      4*M*(∫ x, (p x-1)^2 ∂uniform) + 16*(∫ x, (p x-1-f x)^2 ∂uniform) := by
  let u x := p x-1
  let r x := p x-1-f x
  let e x := (p x + p (antipode x))/2
  let g x := Real.sqrt (p x * p (antipode x))
  have hu : MemLp u 2 uniform := hp.sub (memLp_const _)
  have hr : MemLp r 2 uniform := hu.sub (lpCont f.continuous)
  have hq : MemLp (fun x => p (antipode x)) 2 uniform := hp.comp_measurePreserving
    (show MeasurePreserving antipode uniform uniform from
      ⟨continuous_antipode.measurable,uniform_reverse⟩)
  have he : Integrable e uniform :=
    ((hp.integrable (by norm_num)).add (hq.integrable (by norm_num))).div_const _
  have he' : (∫ x, e x ∂uniform) = 1 := by
    unfold e
    rw [integral_div,integral_add (hp.integrable (by norm_num))
      (hq.integrable (by norm_num)),reversal_integral,hi]; norm_num
  have hg : Integrable g uniform := by
    apply he.mono' (hme.mul (hme.comp continuous_antipode.measurable)).sqrt.aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    change ‖Real.sqrt (p x*p (antipode x))‖ ≤ (p x + p (antipode x))/2
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sqrt_le_left (div_nonneg (add_nonneg (hn _) (hn _)) (by norm_num))]
    nlinarith [sq_nonneg (p x - p (antipode x))]
  have ho := (sq_int (odd_lp hp)).div_const 2
  obtain ⟨h1,h2⟩ := sym_sq hu
  obtain ⟨h3,h4⟩ := sym_sq hr
  have hl := integral_mono ((he.sub hg).sub ho)
    ((h1.const_mul (2*M)).add (h3.const_mul 8)) (fun x => pair_remainder
      (hn x) (hn (antipode x)) (hb x) (hb (antipode x)))
  simp only [Pi.add_apply,Pi.sub_apply] at hl
  have hf : Integrable (fun x => e x - g x) uniform := he.sub hg
  rw [integral_sub hf ho, integral_sub he hg,he',integral_div,
    integral_add (h1.const_mul _) (h3.const_mul _), integral_const_mul,integral_const_mul,h2,h4] at hl
  rw [chi_areaLaw hme hn hi]
  unfold u r g at hl
  linarith

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

def cutoff (N : ℕ) := 7 * (N+3)
def lambdaStar (N : ℕ) := eig (nextOdd N)

lemma star_pos (N : ℕ) : 0 < lambdaStar N :=
  eig_pos (lt_of_le_of_lt (Nat.zero_le _) (nextOdd_spec N).1)

lemma high_cost {i N : ℕ} (hi : cutoff N < i) : 49 * lambdaStar N ≤ eig i := by
  have h : nextOdd N ≤ N+2 := by unfold nextOdd; omega
  have h' : 7*((nextOdd N:ℝ)+1) ≤ i := by
    exact_mod_cast (show 7*(nextOdd N+1) ≤ i by unfold cutoff at hi; omega)
  unfold lambdaStar eig
  nlinarith

lemma excess_bound {N : ℕ} {p : X → ℝ} {g : X → V} (h : Admissible N p g)
    (hm : Measurable p) (hn : ∀ x, 0 ≤ p x) (r : ScalarL2)
    (hl : ∀ i ≤ cutoff N, ∀ a, ⟪r,Y i a⟫ = 0)
    (hh : ∀ i > cutoff N, ∀ a, ⟪r,Y i a⟫ = ⟪h.sob.lp.toLp p,Y i a⟫) :
    lambdaStar N * ((∫ x, oddPart p x^2 ∂uniform) + 36*‖r‖^2) ≤ energy g := by
  let u := (odd_lp h.sob.lp).toLp _
  let K := lambdaStar N
  have hk : 0 < K := star_pos N
  have hmom (i : ℕ) (a : X) (hi : i ≤ N) (ho : Odd i) : ⟪h.sob.lp.toLp p,Y i a⟫ = 0 := by
    have hx := h.matchU _ (uni_proj a (uni_mono hi (uni_leg i)))
    have hi' : 0 < i := by rw [Nat.odd_iff] at ho; omega
    rw [areaLaw_int hm hn] at hx
    rw [Y,pair_real]
    exact hx.trans (mode_mean hi' a)
  have aux (t : ℝ) (ht : |t| ≤ 6) : K * ‖u + t • r‖^2 ≤ energy g := by
    let w (i : ℕ) := (if Odd i ∧ N < i then (1:ℝ) else 0) +
      (if cutoff N < i then t else 0)
    have hw (i : ℕ) : K * w i ^ 2 ≤ eig i := by
      by_cases hb : cutoff N < i
      · have hl' : |w i| ≤ 7 := by
          unfold w
          rw [if_pos hb]
          split <;> exact abs_le.mpr ⟨by linarith [(abs_le.mp ht).1],
            by linarith [(abs_le.mp ht).2]⟩
        have ht' : w i ^ 2 ≤ 49 := by nlinarith [sq_abs (w i),abs_nonneg (w i)]
        exact le_trans (mul_le_mul_of_nonneg_left ht' hk.le)
          (by rw [mul_comm]; exact high_cost hb)
      · unfold w
        rw [if_neg hb,add_zero]
        split
        next hg =>
          rw [one_pow,mul_one]
          exact eig_mono ((nextOdd_spec N).2.2 i hg.2 hg.1)
        next => simp [eig]; positivity
    have he (i : ℕ) (a : X) :
        ⟪u + t • r,Y i a⟫ = w i * ⟪h.sob.lp.toLp p,Y i a⟫ := by
      rw [inner_add_left,real_inner_smul_left,odd_inner h.sob.lp]
      by_cases hi : cutoff N < i
      · rw [hh i hi a]
        have hn' : N < i := by unfold cutoff at hi; omega
        rcases Nat.even_or_odd i with ho|ho
        · simp [w,hi,ho.neg_one_pow,Nat.not_odd_iff_even.mpr ho]
        · simp [w,hi,ho.neg_one_pow,ho,hn']; ring
      · rw [hl i (le_of_not_gt hi) a]
        rcases Nat.even_or_odd i with ho|ho
        · simp [w,hi,ho.neg_one_pow,Nat.not_odd_iff_even.mpr ho]
        · by_cases hi' : N < i
          · simp [w,hi,ho.neg_one_pow,ho,hi']
          · simp [hmom i a (le_of_not_gt hi') ho]
    rw [← energy_norm h.sob.lg]
    apply weighted_gap (fun i => K*w i/eig i) _ (u + t • r) (h.sob.lg.toLp _)
    · intro i a
      rw [he,h.sob.mode_pair]
      by_cases hi : i = 0
      · subst i
        simp [w,cutoff]
      have := eig_pos (Nat.pos_of_ne_zero hi)
      field_simp
    · intro i
      by_cases hi : i = 0
      · subst i
        simpa [eig] using hk.le
      have := eig_pos (Nat.pos_of_ne_zero hi)
      dsimp only
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left (hw i) hk.le]
  have hp := aux 6 (by norm_num)
  have hn' := aux (-6) (by norm_num)
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs] at hp hn'
  norm_num at hp hn'
  have he : ‖u‖^2 = ∫ x, oddPart p x^2 ∂uniform := square_norm _
  rw [← he]
  change K * _ ≤ _
  linarith


lemma low_max (N : ℕ) {E s : ℝ} (hE : 0 ≤ E) (hs : 0 ≤ s)
    (h : s ≤ E / eig (N+1)) :
    s * ((cutoff N : ℝ)+1)^3 ≤ (128*((N:ℝ)+1)*Real.sqrt E)^2 ∧
    4*(128*((N:ℝ)+1)*Real.sqrt E)*s ≤ 512*(E*Real.sqrt E) := by
  let y := (N:ℝ)+1
  have hy : 1 ≤ y := by unfold y; simp
  have h1 : s*y^2 ≤ E := by
    have h' := (le_div_iff₀ (eig_pos (Nat.succ_pos N))).mp h
    apply le_trans _ h'
    apply mul_le_mul_of_nonneg_left _ hs
    unfold y eig; push_cast; nlinarith
  have h2 : s*y ≤ E := (mul_le_mul_of_nonneg_left (by nlinarith : y ≤ y^2) hs).trans h1
  constructor
  · have h3 : (cutoff N:ℝ)+1 ≤ 22*y := by unfold cutoff y; push_cast; linarith
    apply le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h3 3) hs)
    rw [mul_pow _ (Real.sqrt E),Real.sq_sqrt hE]
    change _ ≤ (128*y)^2 * E
    have ha := mul_le_mul_of_nonneg_right h1 (show 0 ≤ y by linarith)
    have hb := mul_le_mul_of_nonneg_right (show y ≤ y^2 by nlinarith) hE
    nlinarith [mul_nonneg (sq_nonneg y) hE]
  · change 4*(128*y*Real.sqrt E)*s ≤ _
    nlinarith only [mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg E)]

lemma small_bound {N : ℕ} {E : ℝ} (hE : 0 ≤ E)
    {p : X → ℝ} {g : X → V} (h : Admissible N p g)
    (hm : Measurable p) (hn : ∀ x, 0 ≤ p x) (hg : energy g ≤ E) :
    1 - chi (areaLaw p) ≤ E/(2*lambdaStar N) + 512*(E*Real.sqrt E) := by
  let u := fun x => p x-1
  have hu : MemLp u 2 uniform := h.sob.lp.sub (memLp_const _)
  let U := hu.toLp _
  let B := band (cutoff N)
  let l := B.starProjection U
  have hl : l ∈ B := B.starProjection_apply_mem _
  obtain ⟨f,hf,hmax⟩ := band_uniform hl
  have hs : ‖U‖^2 ≤ E/eig (N+1) := by
    rw [show ‖U‖^2 = _ from square_norm hu]
    exact (spectral_gaps N h.sob hm hn h.matchU).1.trans
      (div_le_div_of_nonneg_right hg (eig_pos (Nat.succ_pos N)).le)
  obtain ⟨hmx,hsm⟩ := low_max N hE (sq_nonneg _) hs
  let M := 128*((N:ℝ)+1)*Real.sqrt E
  have hb (x) : |f x| ≤ M := by
    have h' : f x^2 ≤ M^2 := (hmax x).trans ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (B.norm_starProjection_apply_le U) 2)
        (by positivity)).trans hmx)
    have : 0 ≤ M := by unfold M; positivity
    nlinarith [sq_abs (f x),abs_nonneg (f x)]
  have hx := loss_remainder h.sob.lp hm hn h.mass f hb
  have hr := excess_bound h hm hn (U-l) (by
    intro i hi a
    have ha : Y i a ∈ B := Submodule.subset_span ⟨i,hi,a,rfl⟩
    exact Submodule.inner_left_of_mem_orthogonal ha
      (Submodule.sub_starProjection_mem_orthogonal U)) (by
    intro i hi a
    rw [inner_sub_left,band_orth hi a hl,sub_zero]
    have h1 : U = h.sob.lp.toLp p - (memLp_const (μ := uniform) (p := 2) (1:ℝ)).toLp _ :=
      MemLp.toLp_sub _ _
    rw [h1,inner_sub_left,Y,pair_real (memLp_const _)]
    simp only [one_mul,mode_mean (by omega : 0 < i),sub_zero])
  have hv : ‖U-l‖^2 = ∫ x, (p x-1-f x)^2 ∂uniform := by
    have he : toH f = (lpCont f.continuous).toLp _ := by
      apply Lp.ext
      exact (ContinuousMap.coeFn_toLp uniform _).trans (lpCont f.continuous).coeFn_toLp.symm
    rw [← hf,he,show U = hu.toLp _ from rfl,← MemLp.toLp_sub,square_norm]
    rfl
  rw [hv] at hr
  have he : (∫ x, oddPart p x^2 ∂uniform)/2 + 18*(∫ x, (p x-1-f x)^2 ∂uniform)
      ≤ E/(2*lambdaStar N) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) (star_pos _))).mpr
    linarith
  rw [show ‖U‖^2 = _ from square_norm hu] at hsm
  change 4*M*(∫ x, (p x-1)^2 ∂uniform) ≤ _ at hsm
  linarith [integral_nonneg (μ := uniform) (f := fun x => (p x-1-f x)^2)
    (fun x => sq_nonneg _)]


open Asymptotics Filter Topology

lemma rpow_three_half {E : ℝ} (he : 0 ≤ E) :
    E ^ ((3:ℝ)/2) = E*Real.sqrt E := by
  rcases he.eq_or_lt with rfl|h
  · rw [Real.zero_rpow (by norm_num),zero_mul]
  rw [show (3:ℝ)/2 = 1+1/2 by norm_num,Real.rpow_add h,Real.rpow_one,Real.sqrt_eq_rpow]

/-- Theorem 7.2. The error coefficient is uniform over degrees and budgets. -/
theorem D_remainder (N : ℕ) {E : ℝ} (he : 0 ≤ E) :
    D N E ≤ E/(2*lambdaStar N) + 512*E^((3:ℝ)/2) := by
  rw [rpow_three_half he]
  apply csSup_le (losses_nonempty N he)
  rintro _ ⟨p,g,h,hg,rfl⟩
  obtain ⟨q,hq,hn,heq,hs,hl⟩ := density_rep h.sob h.nn
  rw [hl]
  exact small_bound he ⟨hs,Eventually.of_forall hn,
    (integral_congr_ae heq).symm.trans h.mass,hl ▸ h.matchU⟩ hq hn hg

lemma budget_window (N : ℕ) : ∀ᶠ E : ℝ in 𝓝[>] 0,
    0 < E ∧ E ≤ eig (nextOdd N)/(2*nextOdd N+1:ℝ) := by
  have h := star_pos N
  unfold lambdaStar at h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by positivity : 0 < eig (nextOdd N)/(2*nextOdd N+1:ℝ)))] with E he hE
  exact ⟨he,le_of_lt hE⟩

/-- Theorem 7.2. Sharp expansion and limiting coefficient at zero. -/
theorem smallEnergy (N : ℕ) :
    ((fun E : ℝ => D N E - E/(2*lambdaStar N)) =O[𝓝[>] 0]
      fun E => E^((3:ℝ)/2)) ∧
    Tendsto (fun E => D N E/E) (𝓝[>] 0) (𝓝 (1/(2*lambdaStar N))) := by
  constructor
  · refine isBigO_iff.mpr ⟨512,?_⟩
    filter_upwards [budget_window N] with E he
    have hl : E/(2*lambdaStar N) ≤ D N E := (D_lower N he.1.le he.2).1
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hl),Real.norm_of_nonneg
      (Real.rpow_nonneg he.1.le _)]
    linarith [D_remainder N he.1.le]
  · have ht : Tendsto (fun E => 1/(2*lambdaStar N) + 512*Real.sqrt E) (𝓝[>] 0)
        (𝓝 (1/(2*lambdaStar N))) := by
      simpa using (tendsto_const_nhds (x := 1/(2*lambdaStar N))).add
        ((tendsto_const_nhds (x := (512:ℝ))).mul (Real.continuous_sqrt.continuousWithinAt
          (s := Ioi (0:ℝ)) (x := 0)).tendsto)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := 1/(2*lambdaStar N))) ht ?_ ?_
    · filter_upwards [budget_window N] with E he
      apply (le_div_iff₀ he.1).mpr
      rw [div_mul_eq_mul_div,one_mul]; exact (D_lower N he.1.le he.2).1
    · filter_upwards [budget_window N] with E he
      apply (div_le_iff₀ he.1).mpr
      refine (D_remainder N he.1.le).trans_eq ?_
      rw [rpow_three_half he.1.le]; ring

theorem no_global_bound (N : ℕ) :
    ∃ p g, Admissible N p g ∧ Smooth p ∧ (∀ x, 0 < p x) ∧
      energy g / (2*lambdaStar N) < 1 - chi (areaLaw p) := by
  let n := nextOdd N
  obtain ⟨a,_⟩ := (Eventually.of_forall (fun _ : X => True.intro) : ∀ᵐ _ ∂uniform, True).exists
  have ht : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  refine ⟨_,_,pert_ok (nextOdd_spec N).1 a ht,?_,?_,?_⟩
  · have hl : ContDiff ℝ (↑(⊤ : ℕ∞)) (leg n) := by
      have h := uni_leg n
      generalize leg n = f at h ⊢
      induction h using Submodule.span_induction with
      | mem p hp => obtain ⟨i,_,rfl⟩ := hp; fun_prop
      | zero => exact contDiff_const
      | add _ _ _ _ h k => exact h.add k
      | smul r _ _ h => exact (contDiff_const (c := r)).smul h
    exact ⟨fun y => 1+(1/2:ℝ)*leg n ⟪a.val,y⟫,
      contDiff_const.add (contDiff_const.mul (hl.comp (innerSL ℝ a.val).contDiff)),fun _ => rfl⟩
  · intro x
    unfold pert
    linarith [(abs_le.mp (mode_unit (nextOdd N) a x)).1]
  · apply lt_of_eq_of_lt _ ((trial_loss _ (nextOdd_spec N).2.1 a ht).2 (by norm_num))
    rw [pert_energy]
    have h := star_pos N
    unfold lambdaStar at h ⊢
    field_simp

end AntipodalAffinity
end
