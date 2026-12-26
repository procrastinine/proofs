import Kpz.ThermalTransport.CurrentVariance
import Kpz.ThermalTransport.Packet
import Kpz.ThermalHierarchy.ScaleSplit

/-!
# The variance of the integrated current of a packet

A packet is a finite linear combination of translates of the current. The
squared norm of its time integral is the integral over the momentum of the
squared Fourier transform of the amplitudes times the variance of the current
at that momentum.
-/

noncomputable section

open MeasureTheory Set Filter Kpz.Setting Kpz.ThermalHierarchy
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.ThermalHierarchy.Scale

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : ℝ → H →L[ℂ] H} (hU : Inputs.UGroup U)
include hU

lemma pairing_continuous (w : H) : Continuous fun s => (⟪w,U s w⟫_ℂ).re :=
  Complex.continuous_re.comp (continuous_const.inner (hU.cont w))

/-- The squared norm of an integrated orbit as an integral of its correlation. -/
theorem orbit_sq (w : H) (t : ℝ) :
    ‖orbit U t w‖^2 = ∫ s in (0:ℝ)..t, 2*(t-s)*(⟪w,U s w⟫_ℂ).re := by
  have hr := pairing_continuous hU w
  have h₁ (t : ℝ) : HasDerivAt (fun t => orbit U t w) (U t w) t :=
    intervalIntegral.integral_hasDerivAt_right (orbit_integrable hU w _ _)
      (hU.cont w).stronglyMeasurable.stronglyMeasurableAtFilter (hU.cont w).continuousAt
  have h₂ (t : ℝ) : (⟪orbit U t w,U t w⟫_ℂ).re = ∫ s in (0:ℝ)..t, (⟪w,U s w⟫_ℂ).re := by
    have h₃ : ⟪U t w,orbit U t w⟫_ℂ = ∫ s in (0:ℝ)..t, ⟪U t w,U s w⟫_ℂ :=
      ((innerSL ℂ (U t w)).intervalIntegral_comp_comm (orbit_integrable hU w _ _)).symm
    have h₄ (s : ℝ) : (⟪U t w,U s w⟫_ℂ).re = (⟪w,U (t-s) w⟫_ℂ).re := by
      rw [← inner_conj_symm,Complex.conj_re,← ContinuousLinearMap.adjoint_inner_right,hU.adj,
        ← mul_apply_eq_comp,← hU.add,neg_add_eq_sub]
    have h₅ : IntervalIntegrable (fun s => ⟪U t w,U s w⟫_ℂ) volume 0 t :=
      (continuous_const.inner (hU.cont w)).intervalIntegrable _ _
    rw [← inner_conj_symm,Complex.conj_re,h₃,← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm h₅]
    simp only [Complex.reCLM_apply,h₄]
    rw [intervalIntegral.integral_comp_sub_left (fun s => (⟪w,U s w⟫_ℂ).re),sub_self,sub_zero]
  have hg₁ (t : ℝ) : HasDerivAt (fun t => ∫ s in (0:ℝ)..t, (⟪w,U s w⟫_ℂ).re) (⟪w,U t w⟫_ℂ).re t :=
    intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable _ _)
      hr.stronglyMeasurable.stronglyMeasurableAtFilter hr.continuousAt
  have hr' : Continuous fun s => s*(⟪w,U s w⟫_ℂ).re := continuous_id.mul hr
  have hg₂ (t : ℝ) : HasDerivAt (fun t => ∫ s in (0:ℝ)..t, s*(⟪w,U s w⟫_ℂ).re)
      (t*(⟪w,U t w⟫_ℂ).re) t :=
    intervalIntegral.integral_hasDerivAt_right (hr'.intervalIntegrable _ _)
      hr'.stronglyMeasurable.stronglyMeasurableAtFilter hr'.continuousAt
  have h₆ (t : ℝ) : (∫ s in (0:ℝ)..t, 2*(t-s)*(⟪w,U s w⟫_ℂ).re) =
      2*(t*∫ s in (0:ℝ)..t, (⟪w,U s w⟫_ℂ).re) - 2*∫ s in (0:ℝ)..t, s*(⟪w,U s w⟫_ℂ).re := by
    rw [← intervalIntegral.integral_const_mul t,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun s => 2*(t*(⟪w,U s w⟫_ℂ).re)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun s => 2*(s*(⟪w,U s w⟫_ℂ).re)).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun s _ => by ring
  have h₇ : ∀ t, HasDerivAt (fun t => ‖orbit U t w‖^2 -
      (2*(t*∫ s in (0:ℝ)..t, (⟪w,U s w⟫_ℂ).re) - 2*∫ s in (0:ℝ)..t, s*(⟪w,U s w⟫_ℂ).re)) 0 t := by
    intro t
    have h₈ : HasDerivAt (fun t => ‖orbit U t w‖^2) (2*(⟪orbit U t w,U t w⟫_ℂ).re) t := by
      have h₉ := ((h₁ t).inner ℂ (h₁ t))
      have h₁₀ := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h₉
      have h₁₁ : (fun t => ‖orbit U t w‖^2) = fun t => (⟪orbit U t w,orbit U t w⟫_ℂ).re := by
        funext t
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [h₁₁]
      refine h₁₀.congr_deriv ?_
      rw [Complex.reCLM_apply,Complex.add_re,← inner_conj_symm (U t w),Complex.conj_re]
      ring
    refine (h₈.sub ((((hasDerivAt_id t).mul (hg₁ t)).const_mul 2).sub
      ((hg₂ t).const_mul 2))).congr_deriv ?_
    rw [h₂]
    simp only [id]
    ring
  have h₈ := is_const_of_deriv_eq_zero (fun t => (h₇ t).differentiableAt) (fun t => (h₇ t).deriv) t 0
  have h₉ : orbit U 0 w = 0 := intervalIntegral.integral_same
  rw [h₆]
  simp only [h₉,intervalIntegral.integral_same,norm_zero] at h₈
  linarith

omit hU in
/-- If the correlations of two orbits are close, so are the norms of the integrated orbits. -/
theorem orbit_compare (hU : Inputs.UGroup U) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {V : ℝ → F →L[ℂ] F} (hV : Inputs.UGroup V)
    (w : H) (v : F) {t ε : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc (0:ℝ) t, |(⟪w,U s w⟫_ℂ).re - (⟪v,V s v⟫_ℂ).re| ≤ ε) :
    |‖orbit U t w‖^2 - ‖orbit V t v‖^2| ≤ 2*ε*t^2 := by
  have h₁ := pairing_continuous hU w
  have h₂ := pairing_continuous hV v
  rw [orbit_sq hU,orbit_sq hV,← intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun s => 2*(t-s)*(⟪w,U s w⟫_ℂ).re).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun s => 2*(t-s)*(⟪v,V s v⟫_ℂ).re).intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2*t*ε) fun s hs => ?_).trans
    (le_of_eq (by rw [sub_zero,abs_of_nonneg ht]; ring))
  rw [uIoc_of_le ht] at hs
  rw [← mul_sub,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by linarith [hs.2] : 0 ≤ 2*(t-s))]
  exact mul_le_mul (by linarith [hs.1]) (h s ⟨hs.1.le,hs.2⟩) (abs_nonneg _) (by linarith)

end Kpz.ThermalHierarchy.Scale

namespace Kpz.ThermalTransport

open Kpz.ThermalHierarchy

/-- The Fourier transform of a finite family of real amplitudes at the positions `z`. -/
def hat {ι : Type*} [Fintype ι] (z : ι → ℤ) (ψ : ι → ℝ) (k : ℝ) : ℂ := ∑ x, (ψ x:ℂ)*ph k (z x)

variable {ι : Type*} [Fintype ι] (z : ι → ℤ) (ψ : ι → ℝ)

lemma hat_continuous : Continuous (hat z ψ) :=
  continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_ph (z x))

lemma hat_sq (k : ℝ) : ((‖hat z ψ k‖^2:ℝ):ℂ) = ∑ x, ∑ y, ((ψ x*ψ y:ℝ):ℂ)*ph k (z x - z y) := by
  have h₁ : ((‖hat z ψ k‖^2:ℝ):ℂ) = hat z ψ k*conj (hat z ψ k) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have h₂ (x y : ι) : ph k (z x)*conj (ph k (z y)) = ph k (z x - z y) := by
    unfold ph
    rw [← Complex.exp_conj,← Complex.exp_add]
    congr 1
    simp only [map_neg,map_mul,Complex.conj_I,Complex.conj_ofReal]
    push_cast
    rw [show conj ((z y:ℤ):ℂ) = ((z y:ℤ):ℂ) from map_intCast (starRingEnd ℂ) _]
    ring
  rw [h₁,hat,map_sum,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul,Complex.conj_ofReal,mul_mul_mul_comm,h₂]
  push_cast; rfl

/-- Integration of a Fourier series against the squared transform of a packet. -/
lemma integral_series {d : ℤ → ℂ} (hd : Summable fun m => ‖d m‖) :
    ∫ k in (-Real.pi)..Real.pi, ((‖hat z ψ k‖^2:ℝ):ℂ)*∑' m, ph k m*d m =
      2*Real.pi*∑ x, ∑ y, ((ψ x*ψ y:ℝ):ℂ)*d (z y - z x) := by
  have hs (l : ℤ) : ∫ k in (-Real.pi)..Real.pi, ph k l*∑' m, ph k m*d m = 2*Real.pi*d (-l) := by
    have h₁ (k : ℝ) : ph k l*∑' m, ph k m*d m = ∑' m, ph k (l+m)*d m := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m => ?_
      rw [← mul_assoc]
      congr 1
      unfold ph
      rw [← Complex.exp_add]
      congr 1
      push_cast; ring
    have h₂ (k : ℝ) : Summable fun m => ph k (l+m)*d m :=
      Summable.of_norm (by simpa only [norm_mul,norm_ph,one_mul] using hd)
    have h₃ : HasSum (fun m : ℤ => ∫ k in (-Real.pi)..Real.pi, ph k (l+m)*d m)
        (∫ k in (-Real.pi)..Real.pi, ∑' m, ph k (l+m)*d m) :=
      intervalIntegral.hasSum_integral_of_dominated_convergence (fun m _ => ‖d m‖)
        (fun m => ((continuous_ph (l+m)).mul continuous_const).aestronglyMeasurable)
        (fun m => ae_of_all _ fun k _ => by rw [norm_mul,norm_ph,one_mul])
        (ae_of_all _ fun _ _ => hd) intervalIntegrable_const
        (ae_of_all _ fun k _ => (h₂ k).hasSum)
    have h₄ (m : ℤ) : ∫ k in (-Real.pi)..Real.pi, ph k m =
        if m = 0 then ((2*Real.pi:ℝ):ℂ) else 0 := by
      have := Equilibrium.integral_phase (-Real.pi) m
      rwa [show -Real.pi + 2*Real.pi = Real.pi by ring] at this
    simp only [h₁]
    rw [← h₃.tsum_eq,tsum_eq_single (-l)]
    · rw [intervalIntegral.integral_mul_const,h₄,if_pos (add_neg_cancel l)]
      push_cast; rfl
    · intro m hm
      rw [intervalIntegral.integral_mul_const,h₄,if_neg (fun h => hm (by omega)),zero_mul]
  have hc : Continuous fun k => ∑' m, ph k m*d m :=
    continuous_tsum (fun m => (continuous_ph m).mul continuous_const) hd
      (fun m k => by rw [norm_mul,norm_ph,one_mul])
  have h₁ (k : ℝ) : ((‖hat z ψ k‖^2:ℝ):ℂ)*∑' m, ph k m*d m =
      ∑ x, ∑ y, ((ψ x*ψ y:ℝ):ℂ)*(ph k (z x - z y)*∑' m, ph k m*d m) := by
    rw [hat_sq,Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
  simp only [h₁]
  have hf (x y : ι) : Continuous fun k => ((ψ x*ψ y:ℝ):ℂ)*(ph k (z x - z y)*∑' m, ph k m*d m) :=
    continuous_const.mul ((continuous_ph _).mul hc)
  rw [intervalIntegral.integral_finsetSum fun x _ => (continuous_finsetSum _ fun y _ =>
    hf x y).intervalIntegrable _ _,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [intervalIntegral.integral_finsetSum fun y _ => (hf x y).intervalIntegrable _ _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [intervalIntegral.integral_const_mul,hs,neg_sub]
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The packet of translates of a vector. -/
def Equilibrium.packetSum (E : Equilibrium H) (a : H) : H := ∑ x, (ψ x:ℂ) • E.T (z x) a

lemma Equilibrium.packetSum_pair (E : Equilibrium H) (a : H) (s : ℝ) :
    ⟪E.packetSum z ψ a,E.U s (E.packetSum z ψ a)⟫_ℂ =
      ∑ x, ∑ y, ((ψ x*ψ y:ℝ):ℂ)*⟪a,E.T (z y - z x) (E.U s a)⟫_ℂ := by
  unfold Equilibrium.packetSum
  rw [map_sum,sum_inner]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,E.inner_T,← E.commute,E.add,
    neg_add_eq_sub]
  push_cast; ring

/-- The variance is a continuous function of the momentum. -/
lemma Charge.variance_continuous {E : Equilibrium H} (A : Charge E) (t : ℝ) :
    Continuous fun k => A.spectrum.variance k t :=
  A.weak (BoundedContinuousFunction.ofNormedAddCommGroup (fejer t) (fejer_continuous t) (t^2)
    (fejer_norm t))

/-- The variance of the symmetrized spectrum. -/
lemma Spectrum.symm_variance (X : Spectrum) (k t : ℝ) :
    X.symm.variance k t = (X.variance k t + X.variance (-k) t)/2 := by
  have he (ω : ℝ) : fejer t (-ω) = fejer t ω := by
    unfold fejer
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [neg_mul,Real.cos_neg]
  have hi (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (fejer t) μ :=
    (integrable_const (t^2)).mono' (fejer_continuous t).aestronglyMeasurable
      (ae_of_all _ fun ω => fejer_norm t ω)
  change ∫ ω, fejer t ω ∂symmetrize X.I k = _
  rw [symmetrize,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (by norm_num),
    integral_add_measure (hi _) (hi _),integral_map measurable_neg.aemeasurable
      (fejer_continuous t).aestronglyMeasurable]
  simp only [he]
  unfold variance
  ring

lemma Charge.symm_continuous {E : Equilibrium H} (A : Charge E) (t : ℝ) :
    Continuous fun k => A.spectrum.symm.variance k t := by
  simp only [Spectrum.symm_variance]
  exact ((A.variance_continuous t).add ((A.variance_continuous t).comp continuous_neg)).div_const 2

lemma Charge.symm_even {E : Equilibrium H} (A : Charge E) (t : ℝ) :
    Function.Even fun k => A.spectrum.symm.variance k t := by
  intro k
  simp only [Spectrum.symm_variance,neg_neg]
  ring

/-- **The variance of the integrated current of a packet.** -/
theorem Charge.packet_variance {E : Equilibrium H} (A : Charge E) {t : ℝ} (ht : 0 ≤ t) :
    ∫ k in (-Real.pi)..Real.pi, ‖hat z ψ k‖^2*A.spectrum.variance k t =
      2*Real.pi*‖Scale.orbit E.U t (E.packetSum z ψ A.j)‖^2/A.correlation.χ := by
  obtain ⟨f,hf,hbound⟩ := E.decay A.j A.current A.j A.current |t|
  have hf₀ (m : ℤ) : 0 ≤ f m := (norm_nonneg _).trans (hbound m 0 (by simp))
  have hf₁ : Summable f := Summable.of_nonneg_of_le hf₀
    (fun m => le_mul_of_one_le_left (hf₀ m) (le_add_of_nonneg_right (sq_nonneg _))) hf
  let c (m : ℤ) (s : ℝ) : ℂ := ⟪A.j,E.T m (E.U s A.j)⟫_ℂ
  have hc (m : ℤ) : Continuous (c m) :=
    continuous_const.inner ((E.T m).continuous.comp (E.group.cont A.j))
  have hw (m : ℤ) : Continuous fun s => ((2*(t-s):ℝ):ℂ)*c m s :=
    (by fun_prop : Continuous fun s => ((2*(t-s):ℝ):ℂ)).mul (hc m)
  let d (m : ℤ) : ℂ := ∫ s in (0:ℝ)..t, ((2*(t-s):ℝ):ℂ)*c m s
  have hcs (m : ℤ) (s : ℝ) (hs : s ∈ uIoc 0 t) : ‖((2*(t-s):ℝ):ℂ)*c m s‖ ≤ 2*t*f m := by
    rw [uIoc_of_le ht] at hs
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith [hs.2])]
    refine mul_le_mul (by linarith [hs.1]) (hbound m s ?_) (norm_nonneg _) (by positivity)
    rw [abs_of_pos hs.1,abs_of_nonneg ht]; exact hs.2
  have hd : Summable fun m => ‖d m‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (hf₁.mul_left (2*t*|t-0|))
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (hcs m)).trans (le_of_eq ?_)
    ring
  have hphi (k : ℝ) : (∑' m, ph k m*d m) = ∫ s in (0:ℝ)..t, ((2*(t-s):ℝ):ℂ)*E.phi A.j A.j k s := by
    have h₁ : HasSum (fun m : ℤ => ∫ s in (0:ℝ)..t, ph k m*(((2*(t-s):ℝ):ℂ)*c m s))
        (∫ s in (0:ℝ)..t, ((2*(t-s):ℝ):ℂ)*E.phi A.j A.j k s) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun m _ => 2*t*f m)
        (fun m => (continuous_const.mul (hw m)).aestronglyMeasurable)
        (fun m => ae_of_all _ fun s hs => by rw [norm_mul,norm_ph,one_mul]; exact hcs m s hs)
        (ae_of_all _ fun _ _ => hf₁.mul_left _) intervalIntegrable_const
        (ae_of_all _ fun s _ => ?_)
      have h₂ := (E.summable_phi A.current A.current k s).hasSum.mul_left ((2*(t-s):ℝ):ℂ)
      refine h₂.congr_fun fun m => ?_
      simp only [c]; ring
    rw [← h₁.tsum_eq]
    exact tsum_congr fun m => (intervalIntegral.integral_const_mul _ _).symm
  have hV (k : ℝ) : (∑' m, ph k m*d m).re = A.correlation.χ*A.spectrum.variance k t := by
    have hi : IntervalIntegrable (fun s => ((2*(t-s):ℝ):ℂ)*E.phi A.j A.j k s) volume 0 t := by
      have h₁ : (fun s => E.phi A.j A.j k s) = fun s => charFun (E.μ A.j k) s := by
        funext s; rw [E.transform A.current]
      have h₂ : Continuous fun s => E.phi A.j A.j k s := by rw [h₁]; exact continuous_charFun
      exact ((by fun_prop : Continuous fun s => ((2*(t-s):ℝ):ℂ)).mul h₂).intervalIntegrable _ _
    rw [hphi,A.variance_phi,mul_div_cancel₀ _ A.correlation.χ_pos.ne',← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm hi]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [Complex.reCLM_apply,Complex.re_ofReal_mul]
  have hD : (∑ x, ∑ y, ((ψ x*ψ y:ℝ):ℂ)*d (z y - z x)).re =
      ‖Scale.orbit E.U t (E.packetSum z ψ A.j)‖^2 := by
    have h₁ (s : ℝ) : ((2*(t-s):ℝ):ℂ)*⟪E.packetSum z ψ A.j,E.U s (E.packetSum z ψ A.j)⟫_ℂ =
        ∑ x, ∑ y, ((ψ x*ψ y:ℝ):ℂ)*(((2*(t-s):ℝ):ℂ)*c (z y - z x) s) := by
      rw [E.packetSum_pair,Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _
    have h₂ : (∑ x, ∑ y, ((ψ x*ψ y:ℝ):ℂ)*d (z y - z x)) = ∫ s in (0:ℝ)..t,
        ((2*(t-s):ℝ):ℂ)*⟪E.packetSum z ψ A.j,E.U s (E.packetSum z ψ A.j)⟫_ℂ := by
      simp only [h₁]
      have hg (x y : ι) : Continuous fun s =>
          ((ψ x*ψ y:ℝ):ℂ)*(((2*(t-s):ℝ):ℂ)*c (z y - z x) s) := continuous_const.mul (hw _)
      rw [intervalIntegral.integral_finsetSum fun x _ => (continuous_finsetSum _ fun y _ =>
        hg x y).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [intervalIntegral.integral_finsetSum fun y _ => (hg x y).intervalIntegrable _ _]
      exact Finset.sum_congr rfl fun y _ => (intervalIntegral.integral_const_mul _ _).symm
    have h₃ : IntervalIntegrable (fun s =>
        ((2*(t-s):ℝ):ℂ)*⟪E.packetSum z ψ A.j,E.U s (E.packetSum z ψ A.j)⟫_ℂ) volume 0 t :=
      ((by fun_prop : Continuous fun s => ((2*(t-s):ℝ):ℂ)).mul
        (continuous_const.inner (E.group.cont _))).intervalIntegrable _ _
    rw [h₂,Scale.orbit_sq E.group,← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm h₃]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [Complex.reCLM_apply,Complex.re_ofReal_mul]
  have h := congrArg Complex.re (integral_series z ψ hd)
  have hc₂ : Continuous fun k => ∑' m, ph k m*d m :=
    continuous_tsum (fun m => (continuous_ph m).mul continuous_const) hd
      (fun m k => by rw [norm_mul,norm_ph,one_mul])
  have h₄ : IntervalIntegrable (fun k => ((‖hat z ψ k‖^2:ℝ):ℂ)*∑' m, ph k m*d m) volume
      (-Real.pi) Real.pi :=
    ((Complex.continuous_ofReal.comp ((hat_continuous z ψ).norm.pow 2)).mul
      hc₂).intervalIntegrable _ _
  rw [← Complex.reCLM_apply,← Complex.reCLM.intervalIntegral_comp_comm h₄] at h
  simp only [Complex.reCLM_apply,Complex.re_ofReal_mul,hV] at h
  rw [show (2*(Real.pi:ℂ)) = ((2*Real.pi:ℝ):ℂ) by push_cast; rfl,Complex.re_ofReal_mul,hD] at h
  rw [← h,eq_div_iff A.correlation.χ_pos.ne',← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_congr fun k _ => by ring

variable {z} in
/-- The squared transform has the integral of the squared amplitudes. -/
lemma hat_integral (hz : Function.Injective z) :
    ∫ k in (-Real.pi)..Real.pi, ‖hat z ψ k‖^2 = 2*Real.pi*∑ x, ψ x^2 := by
  classical
  have h₂ := integral_series z ψ (d := Pi.single 0 1) (summable_of_ne_finset_zero (s := {0})
    fun m hm => by rw [Pi.single_eq_of_ne (by simpa using hm),norm_zero])
  have h₃ (k : ℝ) : ∑' m : ℤ, ph k m*(Pi.single 0 1 : ℤ → ℂ) m = 1 := by
    rw [tsum_eq_single 0 fun m hm => by rw [Pi.single_eq_of_ne hm,mul_zero],Pi.single_eq_same]
    unfold ph; simp
  have h₄ (x : ι) : ∑ y, ((ψ x*ψ y:ℝ):ℂ)*(Pi.single 0 1 : ℤ → ℂ) (z y - z x) = ((ψ x^2:ℝ):ℂ) := by
    rw [Finset.sum_eq_single x]
    · rw [sub_self,Pi.single_eq_same,mul_one,sq]
    · intro y _ hy
      rw [Pi.single_eq_of_ne (sub_ne_zero.mpr fun h => hy (hz h)),mul_zero]
    · intro h; exact absurd (Finset.mem_univ x) h
  simp only [h₃,h₄,mul_one] at h₂
  rw [intervalIntegral.integral_ofReal] at h₂
  exact_mod_cast h₂

/-- A common bound for the variance at all momenta bounds the variance of every packet. -/
theorem Charge.packet_upper {E : Equilibrium H} (A : Charge E) (hz : Function.Injective z) {t V : ℝ}
    (ht : 0 ≤ t) (hV : ∀ k, A.spectrum.variance k t ≤ V) :
    ‖Scale.orbit E.U t (E.packetSum z ψ A.j)‖^2 ≤ A.correlation.χ*V*∑ x, ψ x^2 := by
  have hχ := A.correlation.χ_pos
  have h₁ := hat_integral ψ hz
  have h₂ := A.packet_variance z ψ ht
  have h₃ : ∫ k in (-Real.pi)..Real.pi, ‖hat z ψ k‖^2*A.spectrum.variance k t ≤
      (∫ k in (-Real.pi)..Real.pi, ‖hat z ψ k‖^2)*V := by
    rw [← intervalIntegral.integral_mul_const]
    have h₄ : Continuous fun k => ‖hat z ψ k‖^2 := (hat_continuous z ψ).norm.pow 2
    exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((h₄.mul (A.variance_continuous t)).intervalIntegrable _ _)
      ((h₄.mul continuous_const).intervalIntegrable _ _)
      (fun k _ => mul_le_mul_of_nonneg_left (hV k) (sq_nonneg _))
  rw [h₂,h₁,div_le_iff₀ hχ] at h₃
  have := Real.pi_pos
  nlinarith


end Kpz.ThermalTransport
