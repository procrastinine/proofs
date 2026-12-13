module

public import Kpz.Profile.WaveSphereExit

/-!
# Higher moments from radial regression and fourth moments

The tangent term in each squared chord power has nonpositive mean.
Repeatedly subdividing an interval therefore leaves only the second
moment term in the Taylor expansion. The fourth moment bound controls
all higher remainders because the sphere has bounded diameter.
-/

@[expose] public section

noncomputable section

open Real Matrix Filter Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Topology Matrix.Norms.L2Operator ProbabilityTheory

namespace Kpz.Profile.Sphere

open Steps Kpz.Profile.Sphere.Dyadic

namespace Path
namespace Radial

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ mΩ} {n : ℕ} {X : Path Ω n} {H s t h : ℝ} {A : Set Ω}

private lemma scalar_taylor {a b K y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hay : a ≤ K) (hby : b ≤ K) (h : (b-a)^2 ≤ 4*y^2*K) (p : ℕ) :
    b^(p+1) - a^(p+1) - ((p:ℝ)+1)*a^p*(b-a) ≤
      2*p*((p:ℝ)+1)*y^2*K^p := by
  have hk := ha.trans hay
  induction p with
  | zero => norm_num
  | succ p ih =>
    have hh : b^(p+1+1) - a^(p+1+1) - (((p+1:ℕ):ℝ)+1)*a^(p+1)*(b-a) =
        b * (b^(p+1) - a^(p+1) - ((p:ℝ)+1)*a^p*(b-a)) +
          ((p:ℝ)+1)*a^p*(b-a)^2 := by
      push_cast
      ring
    rw [hh]
    calc
      _ ≤ K * (2*p*((p:ℝ)+1)*y^2*K^p) + ((p:ℝ)+1)*K^p*(4*y^2*K) := by
        refine add_le_add ((mul_le_mul_of_nonneg_left ih hb).trans ?_) ?_
        · exact mul_le_mul_of_nonneg_right hby (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hay p)
          (by positivity)) h (sq_nonneg _) (by positivity)
      _ = _ := by push_cast; ring

private lemma chord_taylor (u v w : Vec n) (p : ℕ) :
    dist u w ^ (2*(p+1)) ≤ dist u v ^ (2*(p+1)) +
        2*((p:ℝ)+1)*dist u v^(2*p)*⟪v-u,w-v⟫ +
        (2*((p:ℝ)+1)^2)*dist v w^2*(dist u v+dist v w)^(2*p) := by
  let x := dist u v
  let y := dist v w
  let z := dist u w
  have hx : 0 ≤ x := dist_nonneg
  have hy : 0 ≤ y := dist_nonneg
  have hz : 0 ≤ z := dist_nonneg
  have hb : z ≤ x+y := dist_triangle _ _ _
  have ha : x ≤ z+y := by
    unfold x z y
    rw [dist_comm v w]
    exact dist_triangle _ _ _
  have ht : (z^2-x^2)^2 ≤ 4*y^2*(x+y)^2 := by
    have hd : |z-x| ≤ y := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [show z^2-x^2=(z-x)*(z+x) by ring,mul_pow,← sq_abs (z-x)]
    calc
      _ ≤ y^2*(2*(x+y))^2 := by gcongr; linarith
      _ = _ := by ring
  have he : z^2-x^2 = 2*⟪v-u,w-v⟫ + y^2 := by
    have hh := norm_add_sq_real (v-u) (w-v)
    rw [show v-u+(w-v)=w-u by abel,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,
      dist_comm w u,dist_comm v u,dist_comm w v] at hh
    unfold x y z
    linarith
  have hu := scalar_taylor (sq_nonneg _) (sq_nonneg _)
    (pow_le_pow_left₀ hx (show x ≤ x+y by linarith) 2) (pow_le_pow_left₀ hz hb 2) ht p
  rw [he] at hu
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg x)
    (pow_le_pow_left₀ hx (show x ≤ x+y by linarith) 2) p)
    (show 0 ≤ ((p:ℝ)+1)*y^2 by positivity)
  change z^(2*(p+1)) ≤ x^(2*(p+1))+2*((p:ℝ)+1)*x^(2*p)*_ + _*y^2*(x+y)^(2*p)
  rw [pow_mul,pow_mul,pow_mul,pow_mul]
  linarith only [hu,hh,show 0 ≤ (p:ℝ)*y^2*((x+y)^2)^p by positivity,
    show 0 ≤ y^2*((x+y)^2)^p by positivity]

private lemma power_gain {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y ≤ 2) (p : ℕ) :
    y^2*(x+y)^(2*p) ≤ 2^(4*p)*(x^(2*p)*y^2 + y^4) := by
  rcases le_total y x with h|h
  · calc
      _ ≤ y^2*(4*x)^(2*p) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (sq_nonneg _)
      _ = 2^(4*p)*(x^(2*p)*y^2) := by
        rw [mul_pow,show (4:ℝ)=2^2 by norm_num,← pow_mul,show 2*(2*p)=4*p by omega]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  cases p with
  | zero => simp; positivity
  | succ p =>
    calc
      _ ≤ y^2*(2*y)^(2*(p+1)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (sq_nonneg _)
      _ = 2^(2*(p+1))*y^(2*p)*y^4 := by rw [mul_pow]; ring
      _ ≤ 2^(2*(p+1))*2^(2*(p+1))*y^4 := by
        gcongr
        exact (pow_le_pow_left₀ hy hy' (2*p)).trans
          (pow_le_pow_right₀ (by norm_num) (by omega))
      _ ≤ _ := by
        rw [← pow_add,show 2*(p+1)+2*(p+1)=4*(p+1) by omega]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

private def coefficient (p : ℕ) : ℝ := 2*((p:ℝ)+1)^2 * 2^(4*p)

private lemma expansion (u v w : Vec n) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (p : ℕ) :
    dist u w ^ (2*(p+1)) ≤ dist u v ^ (2*(p+1)) +
        2*((p:ℝ)+1)*dist u v^(2*p)*⟪v-u,w-v⟫ +
        coefficient p * (dist u v^(2*p)*dist v w^2 + dist v w^4) := by
  refine (chord_taylor u v w p).trans (add_le_add_right ?_ _)
  unfold coefficient
  rw [mul_assoc (2*((p:ℝ)+1)^2) (dist v w ^ 2),mul_assoc (2*((p:ℝ)+1)^2) (2^(4*p))]
  exact mul_le_mul_of_nonneg_left (power_gain dist_nonneg dist_nonneg (edge_le_two hv hw) p)
    (by positivity)

private lemma linear_term (hX : X.Radial μ ℱ H) {b : ℝ}
    (hs : 0 ≤ s) (hb : s ≤ b) (ht : b ≤ t) (hh : t-b ≤ 1)
    {W : Ω → ℝ} (hw : CompactObservable (ℱ b) W) (hp : ∀ ω, 0 ≤ W ω) :
    let J := fun ω => W ω * ⟪X.x b ω - X.x s ω,X.x t ω - X.x b ω⟫
    Integrable J μ ∧ (∫ ω, J ω ∂μ) ≤ 0 := by
  intro J
  let f := fun ω => W ω • innerSL ℝ (X.x b ω - X.x s ω)
  have h₁ := hX.obs (hs.trans hb)
  have h₂ := (hX.obs hs).mono (ℱ.mono hb)
  have hf : CompactObservable (ℱ b) f := (hw.prod (h₁.prod h₂)).map
    (show Continuous (fun p : ℝ × Vec n × Vec n => p.1 • innerSL ℝ (p.2.1-p.2.2))
      from continuous_fst.smul ((innerSL ℝ).continuous.comp
        (continuous_snd.fst.sub continuous_snd.snd)))
  have hi : ∀ t : ℝ, 0 ≤ t → Integrable (fun ω => f ω (X.x t ω)) μ :=
    fun t ht => (((hf.mono (ℱ.le _)).prod ((hX.obs ht).mono (ℱ.le _))).map
      (show Continuous (fun p : (Vec n →L[ℝ] ℝ) × Vec n => p.1 p.2)
        from continuous_fst.clm_apply continuous_snd)).integrable μ
  obtain ⟨a,ha,he⟩ := hX.test_mean (hs.trans hb) ht hh hf MeasurableSet.univ
  rw [Measure.restrict_univ] at he
  have hpos : 0 ≤ ∫ ω, f ω (X.x b ω) ∂μ := by
    apply integral_nonneg
    intro ω
    change 0 ≤ W ω * ⟪X.x b ω-X.x s ω,X.x b ω⟫
    apply mul_nonneg (hp ω)
    rw [inner_sub_left,real_inner_self_eq_norm_sq,X.unit,one_pow,sub_nonneg]
    have hi := norm_sub_sq_real (X.x s ω) (X.x b ω)
    rw [X.unit,X.unit] at hi
    nlinarith [sq_nonneg ‖X.x s ω - X.x b ω‖]
  have he' : J = fun ω => f ω (X.x t ω) - f ω (X.x b ω) := by
    funext ω
    rw [← map_sub]
    rfl
  rw [he']
  refine ⟨(hi _ ((hs.trans hb).trans ht)).sub (hi _ (hs.trans hb)),?_⟩
  rw [integral_sub (hi _ ((hs.trans hb).trans ht)) (hi _ (hs.trans hb)),he]
  exact sub_nonpos.mpr (mul_le_of_le_one_left hpos ha)

private lemma weighted_two (hX : X.Radial μ ℱ H) (hs : 0 ≤ s)
    (ht : s < t) (hh : t-s ≤ 1)
    {W : Ω → ℝ} (hw : CompactObservable (ℱ s) W) (hp : ∀ ω, 0 ≤ W ω) :
    let J := fun ω => W ω * dist (X.x s ω) (X.x t ω)^2
    Integrable J μ ∧ (∫ ω, J ω ∂μ) ≤ ((1+H)*(t-s)) * ∫ ω, W ω ∂μ := by
  intro J
  let d := fun ω => dist (X.x s ω) (X.x t ω)
  have hv := hX.fourth_time hs le_rfl ht.le le_rfl hh hw hp MeasurableSet.univ
  have h₄ : (∫ ω, W ω * d ω^4 ∂μ) ≤ (∫ ω, W ω ∂μ) * (H*(t-s)^2) := by
    simpa only [Measure.restrict_univ] using hv.2
  have hi := (hw.mono (ℱ.le _)).integrable μ
  have hz : Integrable J μ := (((hw.mono (ℱ.le _)).prod (hX.chord hs (hs.trans ht.le) 2)).map
    (show Continuous (fun p : ℝ × ℝ => p.1*p.2) by fun_prop)).integrable μ
  refine ⟨hz,?_⟩
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
  have he : ∀ ω, (t-s)*J ω ≤ (t-s)^2*W ω + W ω*d ω^4 := by
    intro ω
    change (t-s)*(W ω*d ω^2) ≤ _
    have hl : (t-s)*d ω^2 ≤ (t-s)^2+d ω^4 := by
      nlinarith [sq_nonneg (t-s-d ω^2),sq_nonneg (t-s),sq_nonneg (d ω^2)]
    linarith only [mul_le_mul_of_nonneg_left hl (hp ω)]
  rw [← integral_const_mul]
  refine (integral_mono (hz.const_mul _) ((hi.const_mul _).add hv.1) he).trans ?_
  rw [integral_add' (hi.const_mul _) hv.1,integral_const_mul]
  unfold d at h₄
  linarith only [h₄]

private def moment (X : Path Ω n) (μ : Measure Ω) (p : ℕ) (s t : ℝ) :=
  ∫ ω,dist (X.x s ω) (X.x t ω)^(2*p) ∂μ

private lemma next (hX : X.Radial μ ℱ H) {b : ℝ}
    (hs : 0 ≤ s) (hb : s ≤ b) (ht : b < t) (hh : t-b ≤ 1) (p : ℕ) :
    moment X μ (p+1) s t ≤ moment X μ (p+1) s b +
      coefficient p * ((1+H)*(t-b)*moment X μ p s b + H*(t-b)^2) := by
  let W := fun ω => dist (X.x s ω) (X.x b ω)^(2*p)
  have hw : CompactObservable (ℱ b) W :=
    (((hX.obs hs).mono (ℱ.mono hb)).prod (hX.obs (hs.trans hb))).map
      (show Continuous (fun y : Vec n × Vec n => dist y.1 y.2^(2*p)) by fun_prop)
  have hp : ∀ ω, 0 ≤ W ω := fun _ => by unfold W; positivity
  have h₁ := hX.linear_term hs hb ht.le hh hw hp
  have h₂ := hX.weighted_two (hs.trans hb) ht hh hw hp
  have h₄ : (∫ ω, dist (X.x b ω) (X.x t ω)^4 ∂μ) ≤ H*(t-b)^2 := by
    simpa using hX.weighted_fourth (hs.trans hb) ht.le hh
      (CompactObservable.const (ℱ b) (1:ℝ)) (fun _ => zero_le_one) MeasurableSet.univ
  have i₄ := (hX.chord (hs.trans hb) ((hs.trans hb).trans ht.le) 4).integrable μ
  have i₁ := h₁.1.const_mul (2*((p:ℝ)+1))
  have i₂ := (h₂.1.add i₄).const_mul (coefficient p)
  have i₀ := (hX.chord hs (hs.trans hb) (2*(p+1))).integrable μ
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
    ((i₀.add i₁).add i₂) (Eventually.of_forall fun ω => ?_)).trans ?_
  · simpa only [Pi.add_apply,mul_assoc,W] using
      expansion (X.x s ω) (X.x b ω) (X.x t ω) (X.unit _ _) (X.unit _ _) p
  rw [integral_add' (i₀.add i₁) i₂,integral_add' i₀ i₁,
    integral_const_mul,integral_const_mul,integral_add' h₂.1 i₄]
  refine add_le_add (add_le_of_nonpos_right ?_) ?_
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h₁.2
  exact mul_le_mul_of_nonneg_left (add_le_add h₂.2 h₄) (by unfold coefficient; positivity)

private lemma subdivision {f : ℝ → ℝ} {M K : ℝ} (hst : s < t) (hf : f s = 0)
    (h : ∀ a b : ℝ, s ≤ a → a < b → b ≤ t →
      f b ≤ f a + (M*(b-a) + K*(b-a)^2)) :
    f t ≤ M*(t-s) := by
  have he : Tendsto (fun k : ℕ => M*(t-s)+K*(t-s)^2/(k:ℝ)) atTop (𝓝 (M*(t-s))) := by
    simpa using (tendsto_const_nhds (x := M*(t-s))).add
      ((tendsto_const_nhds (x := K*(t-s)^2)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine ge_of_tendsto he ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  let δ := (t-s)/(k:ℝ)
  have hd : 0 < δ := div_pos (sub_pos.mpr hst) hk'
  let v := fun i : ℕ => s + i*δ
  have hv : v k = t := by unfold v δ; field_simp; ring
  have hi : ∀ i ≤ k, f (v i) ≤ i*(M*δ+K*δ^2) := by
    intro i
    induction i with
    | zero => simp [v,hf]
    | succ i ih =>
      intro hi
      have hv' : v (i+1) = v i + δ := by unfold v; push_cast; ring
      have hn : s ≤ v i := le_add_of_nonneg_right (by positivity)
      have hm : v (i+1) ≤ t := by
        rw [← hv]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hd.le) _
      have hx := h _ _ hn (show v i < v (i+1) by rw [hv']; linarith) hm
      rw [show v (i+1)-v i=δ by linarith] at hx
      push_cast
      linarith only [hx,ih (by omega)]
  have hr := hi k le_rfl
  rw [hv] at hr
  exact hr.trans_eq (by unfold δ; field_simp)

/-- All even increment moments have diffusive scaling. -/
theorem moments (hX : X.Radial μ ℱ H) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → t-s ≤ 1 →
      (∫ ω,dist (X.x s ω) (X.x t ω)^(2*p) ∂μ) ≤ C*(t-s)^p := by
  induction p with
  | zero => exact ⟨1,zero_le_one,by simp⟩
  | succ p ih =>
    obtain ⟨K,hK,hk⟩ := ih
    have hH := hX.positive
    have hc : 0 ≤ coefficient p := by unfold coefficient; positivity
    refine ⟨coefficient p*(1+H)*K,by positivity,?_⟩
    intro s t hs ht hh
    rcases ht.eq_or_lt with rfl|hst
    · simp
    rw [pow_succ,← mul_assoc]
    refine subdivision (f := moment X μ (p+1) s) (K := coefficient p*H) hst
      (by simp [moment]) ?_
    intro a b ha hab hb
    refine (hX.next hs ha hab (by linarith) p).trans (add_le_add_right ?_ _)
    have hl : moment X μ p s a ≤ K*(t-s)^p :=
      (hk s a hs ha (by linarith)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr ha) (by linarith) _) hK)
    have hz := mul_le_mul_of_nonneg_left hl
      (show 0 ≤ coefficient p * ((1+H)*(b-a)) from mul_nonneg hc
        (mul_nonneg (by positivity) (sub_nonneg.mpr hab.le)))
    linarith only [hz]

/-- On every compact interval, every sufficiently fine dyadic edge
has length at most the mesh size raised to any fixed power below one half. -/
theorem increments (hX : X.Radial μ ℱ H) {γ : ℝ} (hγ : γ < 1/2) (N : ℕ) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ i < N*2^m,
      dist ((X.mesh m ω).x i) ((X.mesh m ω).x (i+1)) ≤ step m^γ := by
  obtain ⟨p,hp⟩ := exists_nat_gt (1/(1-2*γ))
  have hδ : 0 < (p:ℝ)*(1-2*γ)-1 := sub_pos.mpr ((div_lt_iff₀ (by linarith)).mp hp)
  obtain ⟨C,hC,hc⟩ := hX.moments p
  let B := fun m i => {ω | (step m^γ)^(2*p) ≤
    dist (X.x (node m i) ω) (X.x (node m (i+1)) ω)^(2*p)}
  let E := fun m => ⋃ i ∈ Finset.range (N*2^m), B m i
  have hb : ∀ m i, (step m^γ)^(2*p)*μ.real (B m i) ≤ C*(step m)^p := by
    intro m i
    have hx := hX.chord (node_nonneg m i) (node_nonneg m (i+1)) (2*p)
    refine (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => by
      change 0 ≤ dist _ _ ^ (2*p)
      positivity) (hx.integrable μ) _).trans ?_
    have hs : node m (i+1)-node m i = step m := by rw [node_next,add_sub_cancel_left]
    have ht := hc _ _ (node_nonneg m i) (node_mono m (Nat.le_succ i)) (hs.le.trans (step_le m))
    rwa [hs] at ht
  have he : ∀ m, μ.real (E m) ≤ N*C*step m ^ ((p:ℝ)*(1-2*γ)-1) := by
    intro m
    have hs := step_pos m
    apply le_of_mul_le_mul_left _ (show 0 < (step m^γ)^(2*p) by positivity)
    refine (mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun i _ => hb m i)).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have hw : step m ^ p = step m * ((step m^γ)^(2*p) * step m ^ ((p:ℝ)*(1-2*γ)-1)) := by
      rw [← Real.rpow_mul_natCast hs.le,← Real.rpow_add hs]
      conv_rhs => lhs; rw [← Real.rpow_one (step m)]
      rw [← Real.rpow_add hs,← Real.rpow_natCast]
      push_cast
      congr 1
      ring
    rw [hw]
    conv_rhs => rw [← step_card m N]
    exact le_of_eq (by ring)
  filter_upwards [ae_small hδ he] with ω hω
  filter_upwards [hω] with m hm
  intro i hi
  have hs := step_pos m
  exact le_of_not_ge fun hg => hm (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,
    pow_le_pow_left₀ (by positivity) hg _⟩)

end Radial
end Path
end Kpz.Profile.Sphere
