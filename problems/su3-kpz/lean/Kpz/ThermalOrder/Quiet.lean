import Kpz.ThermalTransport.ProfileRate

/-!
# Currents without ballistic weight

The weight of the current near frequency zero may vanish uniformly at small wave numbers. Then the second moment of the spin grows more slowly than the square of the time, and the normalized
correlation tends to one at wave numbers inversely proportional to the time.
-/

noncomputable section
namespace Kpz.ThermalTransport
open MeasureTheory Filter Set Kpz.Setting
open scoped Topology

/-- The weight in a small window of frequencies tends to zero uniformly at comparable wave numbers. -/
def Spectrum.Quiet (X : Spectrum) : Prop :=
  ∀ ε A : ℝ, 0 < ε → 0 < A → ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w k : ℝ, 0 < w → w ≤ w₀ → |k| ≤ A*w → X.currentMass k w ≤ ε

/-- The current response at wave number zero on the time scale `T`. -/
def Spectrum.diffusivity (X : Spectrum) (T : ℝ) : ℝ := ∫ ω, T/(1+T^2*ω^2) ∂X.I 0

namespace Spectrum
variable {X : Spectrum} {Y : Correlation}

theorem split_window (k : ℝ) {f : ℝ → ℝ} {a b w : ℝ} (hf : Measurable f) (h₀ : ∀ ω, 0 ≤ f ω) (ha : ∀ ω, f ω ≤ a) (hb : 0 ≤ b) (h : ∀ ω, ω ∉ Icc (-w) w → f ω ≤ b) :
    ∫ ω, f ω ∂X.I k ≤ a*X.currentMass k w+b*(X.I k).real univ := by
  have hi : Integrable f (X.I k) := (integrable_const a).mono' hf.aestronglyMeasurable (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (h₀ ω)]; exact ha ω)
  have hs := ((integrable_const (1:ℝ) (μ:=X.I k)).indicator (measurableSet_Icc (a:=-w) (b:=w))).const_mul a
  calc _ ≤ ∫ ω, (a*(Icc (-w) w).indicator (fun _ => (1:ℝ)) ω+b) ∂X.I k := by
        refine integral_mono hi (hs.add (integrable_const b)) fun ω => ?_
        by_cases hω : ω ∈ Icc (-w) w
        · simp only [indicator_of_mem hω,mul_one]
          linarith [ha ω]
        · simp only [indicator_of_notMem hω,mul_zero,zero_add]
          exact h ω hω
    _ = _ := by
        rw [integral_add hs (integrable_const b),integral_const_mul,integral_indicator_const _ measurableSet_Icc,integral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_comm b]
        rfl

theorem outside {w ω : ℝ} (hw : 0 < w) (h : ω ∉ Icc (-w) w) : w^2 ≤ ω^2 := by
  rw [mem_Icc,← abs_le,not_le] at h
  rw [← sq_abs ω]
  exact pow_le_pow_left₀ hw.le h.le 2

theorem variance_window (k t : ℝ) {w : ℝ} (hw : 0 < w) : X.variance k t ≤ t^2*X.currentMass k w+4/w^2*(X.I k).real univ := by
  refine split_window k (fejer_continuous t).measurable (fejer_nonneg t) (fun ω => (le_abs_self _).trans (fejer_norm t ω)) (by positivity) fun ω hω => ?_
  have h := outside hw hω
  have h₁ := fejer_mul t ω
  rw [le_div_iff₀ (by positivity)]
  have h₂ := mul_le_mul_of_nonneg_left h (fejer_nonneg t ω)
  linarith [Real.neg_one_le_cos (ω*t)]

namespace Quiet
variable (h : X.Quiet)
include h

theorem atom : X.I 0 {0} = 0 := by
  have h₁ : (X.I 0).real {0} ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨w,hw,h₂⟩ := h ε 1 hε one_pos
    rw [zero_add]
    have h₃ : ({0} : Set ℝ) ⊆ Icc (-w) w := singleton_subset_iff.mpr ⟨neg_nonpos.mpr hw.le,hw.le⟩
    exact (measureReal_mono h₃).trans (h₂ w 0 hw le_rfl (by rw [abs_zero]; positivity))
  exact ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm h₁ measureReal_nonneg)).resolve_right (measure_ne_top _ _)

/-- The variance of the integrated current divided by the square of the time. -/
theorem variance {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) : ∃ T₀ : ℝ, 0 < T₀ ∧ ∃ w : ℝ, 0 < w ∧ ∀ T k : ℝ, T₀ ≤ T → |k| ≤ A*w → X.variance k T ≤ ε*T^2 := by
  obtain ⟨M,hM,hm⟩ := X.currentBound
  obtain ⟨w,hw,h₁⟩ := h (ε/2) A (by positivity) hA
  refine ⟨1+8*M/(w^2*ε),by positivity,w,hw,fun T k hT hk => ?_⟩
  have h₂ := h₁ w k hw le_rfl hk
  have h₃ : 0 ≤ 8*M/(w^2*ε) := by positivity
  have h₄ : 1+8*M/(w^2*ε) ≤ T^2 := by nlinarith
  have h₅ : 4/w^2*M ≤ ε/2*T^2 := by
    calc _ = ε/2*(8*M/(w^2*ε)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc _ ≤ _ := X.variance_window k T hw
    _ ≤ T^2*(ε/2)+4/w^2*M := by gcongr; exact hm k
    _ ≤ _ := by linarith

theorem second (hf : Y.HasTransform X.S) : Tendsto (fun T => Y.moment 2 T/T^2) atTop (𝓝 0) := by
  have hb {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T : ℝ in atTop, 0 ≤ Y.moment 2 T ∧ Y.moment 2 T ≤ ε*T^2 := by
    obtain ⟨T₀,hT₀,w,hw,h₁⟩ := h.variance hε one_pos
    filter_upwards [eventually_ge_atTop T₀] with T hT
    have h₂ := Y.tendsto_second hf T
    refine ⟨?_,?_⟩
    · have := ge_of_tendsto h₂ (Eventually.of_forall fun k => div_nonneg (X.departure_nonneg k T) (sq_nonneg k))
      linarith
    · have h₃ : ∀ᶠ k : ℝ in 𝓝[≠] 0, X.departure k T/k^2 ≤ ε*T^2/2 := by
        have : ∀ᶠ k : ℝ in 𝓝 0, |k| ≤ 1*w := by
          filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) hw] with k hk
          rwa [Metric.mem_closedBall,Real.dist_eq,sub_zero,← one_mul w] at hk
        filter_upwards [this.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with k hk hk'
        have hk₀ : k ≠ 0 := hk'
        rw [div_le_iff₀ (by positivity),X.departure_variance]
        have h₄ := h₁ T k hT hk
        have h₅ := mul_le_mul (Dk_sq_le k) h₄ (X.variance_nonneg k T) (sq_nonneg k)
        linarith
      have := le_of_tendsto h₂ h₃
      linarith
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨T₀,h₁⟩ := eventually_atTop.mp ((hb (half_pos hε)).and (eventually_gt_atTop 0))
  refine ⟨T₀,fun T hT => ?_⟩
  obtain ⟨⟨h₂,h₃⟩,h₄⟩ := h₁ T hT.le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
  have : 0 < ε*T^2 := by positivity
  linarith

theorem response : Tendsto (fun T => X.diffusivity T/T) atTop (𝓝 0) := by
  obtain ⟨M,hM,hm⟩ := X.currentBound
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨w,hw,h₁⟩ := h (ε/4) 1 (by positivity) one_pos
  have h₂ := h₁ w 0 hw le_rfl (by rw [abs_zero]; positivity)
  refine ⟨1+4*M/(w^2*ε),fun T hT => ?_⟩
  have h₃ : 0 ≤ 4*M/(w^2*ε) := by positivity
  have hT₀ : 0 < T := by linarith
  have h₄ : 4*M/(w^2*ε) ≤ T^2 := by nlinarith
  have h₅ (ω : ℝ) : 0 ≤ T/(1+T^2*ω^2) := by positivity
  have h₆ : X.diffusivity T ≤ T*X.currentMass 0 w+T/(T^2*w^2)*(X.I 0).real univ := by
    refine split_window 0 (by fun_prop) h₅ (fun ω => div_le_self hT₀.le (by nlinarith [mul_nonneg (sq_nonneg T) (sq_nonneg ω)])) (by positivity) fun ω hω => ?_
    refine div_le_div_of_nonneg_left hT₀.le (by positivity) ?_
    have := mul_le_mul_of_nonneg_left (outside hw hω) (sq_nonneg T)
    linarith
  have h₇ : 0 ≤ X.diffusivity T := integral_nonneg h₅
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ hT₀]
  have h₈ : T/(T^2*w^2)*M ≤ ε/4*T := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h₄
    nlinarith
  calc _ ≤ T*(ε/4)+T/(T^2*w^2)*M := h₆.trans (by gcongr; exact hm 0)
    _ < _ := by nlinarith

theorem transform (hf : Y.HasTransform X.S) (ξ : ℝ) : Tendsto (fun L => Y.transform (ξ/L) L) atTop (𝓝 1) := by
  obtain ⟨A,hA,hY⟩ := Y.transform_zero
  rw [Metric.tendsto_atTop']
  intro ε hε
  let δ := ε/(4*(ξ^2+1))
  have hδ : 0 < δ := by positivity
  obtain ⟨T₀,hT₀,w,hw,h₁⟩ := h.variance hδ one_pos
  let L₀ := T₀+|ξ|/w+1+4*A*ξ^2/ε
  refine ⟨L₀,fun L hL => ?_⟩
  have e₁ : 0 ≤ |ξ|/w := by positivity
  have e₂ : 0 ≤ 4*A*ξ^2/ε := by positivity
  simp only [L₀] at hL
  have hL₀ : 0 < L := by linarith
  have h₂ : X.departure (ξ/L) L = Y.transform (ξ/L) 0-Y.transform (ξ/L) L := by
    have h₃ := hf (ξ/L) 0
    simp only [mul_zero,Real.cos_zero] at h₃
    rw [Spectrum.departure,integral_sub (integrable_const _) (X.integrable_cos _ _),h₃,hf (ξ/L) L]
    rfl
  have h₃ : |ξ/L| ≤ 1*w := by
    rw [abs_div,abs_of_pos hL₀,one_mul,div_le_iff₀ hL₀]
    have : |ξ|/w ≤ L := by linarith
    rwa [div_le_iff₀ hw,mul_comm] at this
  have h₄ := h₁ L (ξ/L) (by linarith) h₃
  have h₅ := mul_le_mul (Dk_sq_le (ξ/L)) h₄ (X.variance_nonneg _ _) (sq_nonneg _)
  have h₆ : (ξ/L)^2*(δ*L^2) = ξ^2*δ := by field_simp
  have h₇ : ξ^2*δ ≤ ε/4 := by
    simp only [δ]
    rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h₈ := X.departure_variance (ξ/L) L
  have h₉ := X.departure_nonneg (ξ/L) L
  have h₁₀ := hY (ξ/L)
  have h₁₁ : A*(ξ/L)^2 ≤ ε/4 := by
    have h₁₂ : 4*A*ξ^2/ε ≤ L^2 := by nlinarith
    rw [div_le_iff₀ hε] at h₁₂
    rw [div_pow,mul_div_assoc',div_le_iff₀ (by positivity)]
    linarith
  rw [Real.dist_eq]
  have h₁₃ := abs_le.mp h₁₀
  rw [abs_lt]
  constructor <;> linarith

end Quiet
end Spectrum
end Kpz.ThermalTransport
