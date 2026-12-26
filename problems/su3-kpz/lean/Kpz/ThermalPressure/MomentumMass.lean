import Kpz.ThermalPressure.MomentumLaw
import Kpz.ThermalPressure.JointList
import Kpz.ThermalPressure.VarianceBound
import Kpz.ThermalTransport.PacketNorm

/-!
# The mass of a vector near a momentum

The mass of a vector near a momentum is the mean of a narrow hat under its spectral law. It is
a series over translations, so it is a Lipschitz function of the momentum for a local vector,
with a constant that is the square of the size of the support. A small change of the vector in
norm changes the mass by a small amount. Together the two facts apply to every vector with good
local approximations.
-/

noncomputable section

open Real Filter MeasureTheory Set Kpz.Profile Kpz.Profile.Cut Kpz.Setting
open scoped Topology BigOperators ComplexConjugate InnerProductSpace ENNReal NNReal

namespace Kpz.ThermalTransport.GibbsLimit

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} (G : GibbsLimit η β)

/-- The first moment of the correlations of a local vector is at most the square of the size of
its support. -/
theorem local_moment : ∃ C : ℝ, 0 < C ∧ ∀ {r : ℕ} {v : Loc d}, Supported v r →
    Summable (fun m : ℤ => (1+|(m:ℝ)|)*‖⟪G.form.embed v,G.form.T m (G.form.embed v)⟫_ℂ‖) ∧
      ∑' m : ℤ, (1+|(m:ℝ)|)*‖⟪G.form.embed v,G.form.T m (G.form.embed v)⟫_ℂ‖ ≤
        C*((r:ℝ)+1)^2*‖G.form.embed v‖^2 := by
  obtain ⟨c,hc⟩ : ∃ c, c = G.rate/2 := ⟨_,rfl⟩
  have hc₀ : 0 < c := by rw [hc]; exact half_pos G.decay
  obtain ⟨g,hg⟩ : ∃ g : ℤ → ℝ, g = fun m : ℤ =>
      G.localCoefficient^2*((1+2/c)*Real.exp (-(c/2*|(m:ℝ)|))) := ⟨_,rfl⟩
  have hgs : Summable g := by
    rw [hg]
    exact ((summable_exp_neg_mul_abs (half_pos hc₀)).mul_left _).mul_left _
  have hg₀ (m : ℤ) : 0 ≤ g m := by rw [hg]; positivity
  have hx (x : ℝ) (hx : 0 ≤ x) : (1+x)*Real.exp (-(c*x)) ≤ (1+2/c)*Real.exp (-(c/2*x)) := by
    have h₁ : 1+x ≤ (1+2/c)*Real.exp (c/2*x) := by
      have h₂ := Real.add_one_le_exp (c/2*x)
      have h₃ : x = 2/c*(c/2*x) := by field_simp
      have h₄ : 0 ≤ c/2*x := by positivity
      have h₅ : 0 < 2/c := by positivity
      calc 1+x = 1+2/c*(c/2*x) := by rw [← h₃]
        _ ≤ (1+2/c)*(c/2*x+1) := by nlinarith
        _ ≤ _ := by gcongr
    calc _ ≤ (1+2/c)*Real.exp (c/2*x)*Real.exp (-(c*x)) := by gcongr
      _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 2; ring
  refine ⟨2*(1+2*G.margin)^2+∑' m,g m,by
    have : 0 ≤ ∑' m,g m := tsum_nonneg hg₀
    positivity,fun {r v} hv => ?_⟩
  obtain ⟨n,hn⟩ : ∃ n, n = G.margin*(r+r) := ⟨_,rfl⟩
  obtain ⟨z,hz⟩ : ∃ z, z = ‖G.form.embed v‖^2 := ⟨_,rfl⟩
  have hz₀ : 0 ≤ z := by rw [hz]; positivity
  let I := Finset.Icc (-(n:ℤ)) n
  let f (m : ℤ) := if m ∈ I then (1+(n:ℝ)) else 0
  have hf : Summable f := summable_of_ne_finset_zero (s := I) fun m hm => ite_eq_right hm
  have hb (m : ℤ) : (1+|(m:ℝ)|)*‖⟪G.form.embed v,G.form.T m (G.form.embed v)⟫_ℂ‖ ≤
      (f m + g m)*z := by
    by_cases hm : m ∈ I
    · have h₁ : |(m:ℝ)| ≤ n := by
        rw [abs_le]
        have h₂ := Finset.mem_Icc.mp hm
        constructor
        · exact_mod_cast h₂.1
        exact_mod_cast h₂.2
      have h₂ : ‖⟪G.form.embed v,G.form.T m (G.form.embed v)⟫_ℂ‖ ≤ z := by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [LinearIsometry.norm_map,hz,sq]
      calc _ ≤ (1+(n:ℝ))*z := by gcongr
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hz₀
          change _ ≤ (if m ∈ I then (1+(n:ℝ)) else 0) + g m
          rw [ite_eq_left hm]
          exact le_add_of_nonneg_right (hg₀ m)
    · have h₁ : G.margin*(r+r) ≤ m.natAbs := by simp only [I,Finset.mem_Icc] at hm; omega
      have h₂ := G.local_distant hv hv m h₁
      rw [show f m = 0 from ite_eq_right hm,zero_add]
      calc _ ≤ (1+|(m:ℝ)|)*(G.localCoefficient^2*Real.exp (-(G.rate/2*|(m:ℝ)|))*
            (‖G.form.embed v‖*‖G.form.embed v‖)) := by gcongr
        _ = G.localCoefficient^2*((1+|(m:ℝ)|)*Real.exp (-(c*|(m:ℝ)|)))*z := by
          rw [hc,hz]; ring
        _ ≤ _ := by
          have := hx |(m:ℝ)| (abs_nonneg _)
          simp only [hg]
          gcongr
  have ht := (hf.add hgs).mul_right z
  have hs := Summable.of_nonneg_of_le (fun _ => by positivity) hb ht
  refine ⟨hs,(hs.tsum_le_tsum hb ht).trans ?_⟩
  have hf' : ∑' m, f m = (2*(n:ℝ)+1)*(1+n) := by
    rw [tsum_eq_sum (s := I) (fun m hm => show f m = 0 from ite_eq_right hm),
      Finset.sum_congr rfl (fun m hm => show f m = 1+(n:ℝ) from ite_eq_left hm),
      Finset.sum_const,nsmul_eq_mul]
    have hc : I.card = 2*n+1 := by rw [Int.card_Icc]; omega
    rw [hc]
    push_cast
    ring
  rw [tsum_mul_right,hf.tsum_add hgs,hf',← hz]
  refine mul_le_mul_of_nonneg_right ?_ hz₀
  have h₁ : (n:ℝ)+1 ≤ (1+2*G.margin)*((r:ℝ)+1) := by
    rw [hn]
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) G.margin,Nat.cast_nonneg (α:=ℝ) r]
  have h₂ : (2*(n:ℝ)+1)*(1+n) ≤ 2*((1+2*G.margin)*((r:ℝ)+1))^2 := by
    have h₃ := pow_le_pow_left₀ (by positivity) h₁ 2
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have h₃ : ∑' m, g m ≤ (∑' m, g m)*((r:ℝ)+1)^2 :=
    le_mul_of_one_le_right (tsum_nonneg hg₀) (one_le_pow₀ (by
      have := Nat.cast_nonneg (α:=ℝ) r; linarith))
  calc _ ≤ 2*((1+2*G.margin)*((r:ℝ)+1))^2 + (∑' m, g m)*((r:ℝ)+1)^2 := add_le_add h₂ h₃
    _ = _ := by ring

end Kpz.ThermalTransport.GibbsLimit

namespace Kpz.ThermalPressure.Joint

open ThermalTransport

variable {k k' h : ℝ}

lemma hatCoeff_width (hh : 0 < h) (n : ℤ) : hatCoeff h n ≤ h := by
  have hp : h/(2*π) ≤ h := div_le_self hh.le (by linarith [pi_gt_three])
  refine le_trans ?_ hp
  unfold hatCoeff
  split_ifs with hn
  · exact le_rfl
  have hn' : (0:ℝ) < (n:ℝ)^2 := by positivity
  have h₁ := Real.one_sub_sq_div_two_le_cos (x := n*h)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc (1-Real.cos (n*h))*(2*π) ≤ ((n*h)^2/2)*(2*π) := by gcongr; linarith
    _ = _ := by ring

lemma hatCoeff_total (hh : 0 < h) (hπ : h ≤ π) : ∑' n, hatCoeff h n = 1 := by
  have h₁ := (hat_series hh hπ 0).tsum_eq
  have h₂ : hat h 0 = 1 := by
    change ((max 0 (1-‖(0:AddCircle (2*π))‖/h):ℝ):ℂ) = 1
    simp
  simp only [h₂,fourier_eval_zero,mul_one] at h₁
  rw [← Complex.ofReal_tsum] at h₁
  exact_mod_cast h₁

lemma ph_distance (k k' : ℝ) (n : ℤ) : ‖ph k n - ph k' n‖ ≤ |(n:ℝ)| * |k-k'| := by
  have h₁ : ph k n - ph k' n = ph k' n*(Complex.exp (Complex.I*(-(n*(k-k')):ℝ))-1) := by
    unfold ph
    rw [mul_sub,mul_one,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h₁,norm_mul,norm_ph,one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs,abs_neg,abs_mul]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type*} {R : ι → H →L[ℂ] H} {E : Equilibrium H}
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} [MeasurableSpace X] [BorelSpace X] {e : H}
  (A : Model E R ρ)

/-- The mean of the hat of half width `h` about the momentum `k` under the law of `c`. -/
def Model.mass (k h : ℝ) (c : H) : ℝ := ∫ x, (A.bump k h x : ℝ) ∂cyclicLaw ρ c

lemma Model.mass_nonneg (k h : ℝ) (c : H) : 0 ≤ A.mass k h c :=
  integral_nonneg fun _ => NNReal.coe_nonneg _

lemma Model.mass_series (hh : 0 < h) (hπ : h ≤ π) (c : H) : ((A.mass k h c : ℝ) : ℂ) =
    ∑' n : ℤ, (hatCoeff h n : ℂ)*ph k n*⟪c,E.T n c⟫_ℂ := by
  have h₁ := A.bump_mean (e := c) (k₀ := k) hh hπ 0
  have h₀ : A.time 0 = 1 := A.faithful (by
    rw [A.evolution,map_one]
    exact ContinuousLinearMap.ext fun v => E.time_zero v)
  simp only [E.time_zero,h₀,ContinuousMap.one_apply,mul_one] at h₁
  rw [← h₁,Model.mass,← integral_complex_ofReal]

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
lemma correlation_bound (c : H) (n : ℤ) : ‖⟪c,E.T n c⟫_ℂ‖ ≤ ‖c‖^2 := by
  refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
  rw [LinearIsometry.norm_map,sq]

lemma mass_summable (hh : 0 < h) (c : H) :
    Summable fun n : ℤ => (hatCoeff h n : ℂ)*ph k n*⟪c,E.T n c⟫_ℂ := by
  refine Summable.of_norm_bounded ((hatCoeff_summable hh).mul_right (‖c‖^2)) fun n => ?_
  rw [norm_mul,norm_mul,norm_ph,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (hatCoeff_nonneg hh n)]
  exact mul_le_mul_of_nonneg_left (correlation_bound c n) (hatCoeff_nonneg hh n)

/-- The mass is continuous in the norm of the vector. -/
theorem Model.mass_distance (hh : 0 < h) (hπ : h ≤ π) (c v : H) :
    |A.mass k h c - A.mass k h v| ≤ ‖c-v‖*(‖c‖+‖v‖) := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,A.mass_series hh hπ,
    A.mass_series hh hπ,← (mass_summable hh c).tsum_sub (mass_summable hh v)]
  have hb (n : ℤ) : ‖(hatCoeff h n : ℂ)*ph k n*⟪c,E.T n c⟫_ℂ -
      (hatCoeff h n : ℂ)*ph k n*⟪v,E.T n v⟫_ℂ‖ ≤ hatCoeff h n*(‖c-v‖*(‖c‖+‖v‖)) := by
    rw [← mul_sub,norm_mul,norm_mul,norm_ph,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (hatCoeff_nonneg hh n)]
    refine mul_le_mul_of_nonneg_left ?_ (hatCoeff_nonneg hh n)
    have h₁ : ⟪c,E.T n c⟫_ℂ - ⟪v,E.T n v⟫_ℂ = ⟪c-v,E.T n c⟫_ℂ + ⟪v,E.T n (c-v)⟫_ℂ := by
      rw [map_sub,inner_sub_left,inner_sub_right]; ring
    rw [h₁]
    refine (norm_add_le _ _).trans ((add_le_add (norm_inner_le_norm _ _)
      (norm_inner_le_norm _ _)).trans (le_of_eq ?_))
    rw [LinearIsometry.norm_map,LinearIsometry.norm_map]; ring
  refine (tsum_of_norm_bounded ((hatCoeff_summable hh).mul_right _).hasSum hb).trans (le_of_eq ?_)
  rw [tsum_mul_right,hatCoeff_total hh hπ,one_mul]

/-- The mass of a vector of the cyclic space in terms of its coordinates. -/
lemma Model.mass_coeff (D : Transform ρ e) (hh : 0 < h) (hπ : h ≤ π) {c : H}
    (hc : c ∈ cyclicSpace ρ e) :
    A.mass k h c = ∫ x, (A.bump k h x : ℝ)*‖coeff D c x‖^2 ∂cyclicLaw ρ e := by
  have hsq : Integrable (fun x => ‖coeff D c x‖^2) (cyclicLaw ρ e) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (coeff D c)).aestronglyMeasurable).mp (Lp.memLp _)
  obtain ⟨F,hF⟩ : ∃ F : ℤ → X → ℂ, F = fun n x =>
      (hatCoeff h n : ℂ)*ph k n*(A.space n x*((‖coeff D c x‖^2:ℝ):ℂ)) := ⟨_,rfl⟩
  have hsq' : Integrable (fun x => ((‖coeff D c x‖^2:ℝ):ℂ)) (cyclicLaw ρ e) := hsq.ofReal
  have hn (n : ℤ) (x : X) : ‖F n x‖ = hatCoeff h n*‖coeff D c x‖^2 := by
    rw [hF]
    simp only [norm_mul,Complex.norm_real,norm_ph,A.space_unit,mul_one,one_mul]
    rw [Real.norm_of_nonneg (hatCoeff_nonneg hh n),Real.norm_of_nonneg (by positivity)]
  have hi (n : ℤ) : Integrable (F n) (cyclicLaw ρ e) := by
    refine (hsq.const_mul (hatCoeff h n)).mono' ?_ (ae_of_all _ fun x => (hn n x).le)
    rw [hF]
    exact ((A.space n).continuous.aestronglyMeasurable.mul hsq'.aestronglyMeasurable).const_mul _
  have h₁ := integral_tsum_of_summable_integral_norm hi (by
    simp only [hn,integral_const_mul]
    exact (hatCoeff_summable hh).mul_right _)
  have h₂ (n : ℤ) : ∫ x, F n x ∂cyclicLaw ρ e =
      (hatCoeff h n : ℂ)*ph k n*⟪c,E.T n c⟫_ℂ := by
    have h₃ : E.T n c = ρ (A.space n) c := by rw [A.shift]; rfl
    have h₄ : E.T n c ∈ cyclicSpace ρ e := by
      rw [h₃]; exact cyclicSpace_invariant _ _ _ _ hc
    rw [inner_integral D c h₄,hF]
    simp only
    rw [integral_const_mul]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [coeff_mul D c (A.space n)] with x hx
    rw [h₃,hx]
    have h₅ : ((‖coeff D c x‖^2:ℝ):ℂ) = conj (coeff D c x)*coeff D c x := by
      rw [Complex.conj_mul']; push_cast; rfl
    rw [h₅]; ring
  simp only [h₂] at h₁
  have h₃ := (A.mass_series (k := k) hh hπ c).trans h₁
  have h₄ : ∫ x, ∑' n, F n x ∂cyclicLaw ρ e =
      ((∫ x, (A.bump k h x : ℝ)*‖coeff D c x‖^2 ∂cyclicLaw ρ e : ℝ):ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h₅ := ((A.bump_series (k₀ := k) hh hπ x).mul_right ((‖coeff D c x‖^2:ℝ):ℂ)).tsum_eq
    simp only
    rw [Complex.ofReal_mul,← h₅]
    refine tsum_congr fun n => ?_
    rw [hF]
    ring
  rw [h₄] at h₃
  exact_mod_cast h₃

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- The momentum factor is nearly constant on the support of the hat. -/
lemma Model.delta_chord (hh : 0 < h) {x : X} (hx : A.bump k h x ≠ 0) :
    |‖A.delta x‖ - Dk k| ≤ h := by
  have h₁ : ‖A.delta x‖ = ‖1 - fourier 1 (A.angle x)‖ := by
    rw [Model.delta,← A.fourier_angle (-1) x,_root_.fourier_neg,← Complex.norm_conj,map_sub,
      map_one,Complex.conj_conj]
  have h₂ : Dk k = ‖1 - fourier 1 (k : AddCircle (2*π))‖ := by
    have h₃ : fourier 1 (-(k : AddCircle (2*π))) = conj (fourier 1 (k : AddCircle (2*π))) := by
      rw [fourier_apply,smul_neg,fourier_neg']
    rw [← chord_Dk,Kernel.chord_exp,AddCircle.coe_neg,h₃,← Complex.norm_conj,map_sub,
      map_one,Complex.conj_conj]
  rw [h₁,h₂]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have h₃ : (1 - fourier 1 (A.angle x)) - (1 - fourier 1 (k : AddCircle (2*π))) =
      fourier 1 (k : AddCircle (2*π))*(1 - fourier 1 (A.angle x - (k : AddCircle (2*π)))) := by
    rw [mul_sub,mul_one,← fourier_one_add,add_sub_cancel]; ring
  have h₄ : ‖fourier 1 (k : AddCircle (2*π))‖ = 1 := by
    rw [fourier_apply]; exact Circle.norm_coe _
  rw [h₃,norm_mul,h₄,one_mul]
  exact (fourier_chord _).trans (A.bump_support hh hx).le

/-- The mean of the square of a gradient near a momentum. -/
theorem Model.mass_gradient (D : Transform ρ e) (hh : 0 < h) (hπ : h ≤ π) (hk : h ≤ Dk k) {c : H}
    (hc : c ∈ cyclicSpace ρ e) {f : X → ℂ}
    (hf : ∀ᵐ x ∂cyclicLaw ρ e, A.delta x*coeff D c x = f x) :
    |∫ x, (A.bump k h x : ℝ)*‖f x‖^2 ∂cyclicLaw ρ e - Dk k^2*A.mass k h c| ≤
      3*h*Dk k*A.mass k h c := by
  have hsq : Integrable (fun x => ‖coeff D c x‖^2) (cyclicLaw ρ e) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (coeff D c)).aestronglyMeasurable).mp (Lp.memLp _)
  have hbm : Measurable fun x => (A.bump k h x : ℝ) :=
    measurable_subtype_coe.comp (A.bump_measurable k h)
  have hb₁ (x : X) : (A.bump k h x : ℝ) ≤ 1 := by exact_mod_cast A.bump_le_one hh x
  have hi : Integrable (fun x => (A.bump k h x : ℝ)*‖coeff D c x‖^2) (cyclicLaw ρ e) :=
    hsq.bdd_mul hbm.aestronglyMeasurable (c := 1) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]; exact hb₁ x)
  have h₀ : ∫ x, (A.bump k h x : ℝ)*‖f x‖^2 ∂cyclicLaw ρ e =
      ∫ x, ‖A.delta x‖^2*((A.bump k h x : ℝ)*‖coeff D c x‖^2) ∂cyclicLaw ρ e := by
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    rw [← hx,norm_mul]; ring
  have hi₂ : Integrable (fun x => ‖A.delta x‖^2*((A.bump k h x : ℝ)*‖coeff D c x‖^2))
      (cyclicLaw ρ e) :=
    hi.bdd_mul (A.delta_measurable.norm.pow_const 2).aestronglyMeasurable (c := 4)
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        have := pow_le_pow_left₀ (norm_nonneg _) (A.delta_le x) 2
        linarith)
  rw [h₀,A.mass_coeff D hh hπ hc,← integral_const_mul,← integral_const_mul,
    ← integral_sub hi₂ (hi.const_mul _)]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (hi.const_mul _) (ae_of_all _ fun x => ?_))
  have hw : 0 ≤ (A.bump k h x : ℝ)*‖coeff D c x‖^2 :=
    mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)
  simp only
  rw [← sub_mul,abs_mul,abs_of_nonneg hw]
  by_cases hx : A.bump k h x = 0
  · rw [hx]; simp
  refine mul_le_mul_of_nonneg_right ?_ hw
  have h₁ := A.delta_chord hh hx
  have h₂ : ‖A.delta x‖^2 - Dk k^2 = (‖A.delta x‖ - Dk k)*(‖A.delta x‖ + Dk k) := by ring
  have h₃ := (abs_le.mp h₁).2
  have h₄ := Dk_nonneg k
  rw [h₂,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg (A.delta x)) h₄)]
  calc _ ≤ h*(3*Dk k) := mul_le_mul h₁ (by linarith)
        (add_nonneg (norm_nonneg _) h₄) hh.le
    _ = _ := by ring

section Local
variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {g : GibbsLimit η β}
  {R : ι → g.form.H →L[ℂ] g.form.H} {ρ : C(X,ℂ) →⋆ₐ[ℂ] (g.form.H →L[ℂ] g.form.H)}
  (A : Model g.equilibrium R ρ)

/-- The mass of a local vector: its size and its change with the momentum. -/
theorem local_mass (g : GibbsLimit η β) : ∃ C : ℝ, 0 < C ∧ ∀ {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {ι : Type*}
    {R : ι → g.form.H →L[ℂ] g.form.H} {ρ : C(X,ℂ) →⋆ₐ[ℂ] (g.form.H →L[ℂ] g.form.H)}
    (A : Model g.equilibrium R ρ) {r : ℕ} {v : Loc d}, Supported v r →
    ∀ {k k' h : ℝ}, 0 < h → h ≤ π →
      A.mass k h (g.form.embed v) ≤ h*(C*((r:ℝ)+1)^2*‖g.form.embed v‖^2) ∧
      |A.mass k h (g.form.embed v) - A.mass k' h (g.form.embed v)| ≤
        h*|k-k'| *(C*((r:ℝ)+1)^2*‖g.form.embed v‖^2) := by
  obtain ⟨C,hC,hm⟩ := g.local_moment
  refine ⟨C,hC,fun {X} _ _ _ _ _ {ι R ρ} A {r v} hv {k k' h} hh hπ => ?_⟩
  obtain ⟨hs,ht⟩ := hm hv
  have hT (n : ℤ) : g.equilibrium.T n (g.form.embed v) = g.form.T n (g.form.embed v) := rfl
  constructor
  · rw [← Real.norm_of_nonneg (A.mass_nonneg k h _),← Complex.norm_real,A.mass_series hh hπ]
    refine (tsum_of_norm_bounded (hs.mul_left h).hasSum fun n => ?_).trans ?_
    · rw [norm_mul,norm_mul,norm_ph,mul_one,Complex.norm_real,
        Real.norm_of_nonneg (hatCoeff_nonneg hh n),hT]
      refine mul_le_mul (hatCoeff_width hh n) ?_ (norm_nonneg _) hh.le
      exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (abs_nonneg _))
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left ht hh.le
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,A.mass_series hh hπ,
    A.mass_series hh hπ,← (mass_summable hh _).tsum_sub (mass_summable hh _)]
  refine (tsum_of_norm_bounded (hs.mul_left (h * |k-k'|)).hasSum fun n => ?_).trans ?_
  · rw [← sub_mul,← mul_sub,norm_mul,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (hatCoeff_nonneg hh n),hT]
    calc _ ≤ h*(|(n:ℝ)| * |k-k'|)*‖⟪g.form.embed v,g.form.T n (g.form.embed v)⟫_ℂ‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hatCoeff_width hh n) (ph_distance k k' n)
            (norm_nonneg _) hh.le) (norm_nonneg _)
      _ ≤ h*((1+|(n:ℝ)|) * |k-k'|)*‖⟪g.form.embed v,g.form.T n (g.form.embed v)⟫_ℂ‖ := by
          gcongr; linarith
      _ = _ := by ring
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

end Local
end Kpz.ThermalPressure.Joint
