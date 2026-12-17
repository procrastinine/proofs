import Kpz.ModeExclusion.GroupScale

/-!
# The fixed-time height increment of a stationary mode

The pulse of the spin charge changes only through its two endpoints.
This eliminates the two cubic terms even for modes constructed from
two-time couplings, without a time shift on the full path space.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}


variable {Z : Process Ω}

/-- At fixed time the change across each block is the difference
of two height changes. Their second moments are uniformly bounded
in the position, with no restriction on the dependence on time. -/
def HeightControl (μ : Measure Ω) (Z : Process Ω) : Prop :=
  ∀ t, 0 < t → ∃ (K : ℝ) (D : ℕ → Ω → ℝ), (∀ n, MemLp (D n) 2 μ) ∧
    (∀ n, raw μ (D n) 2 ≤ K) ∧
    ∀ n : ℕ, Z t n - Z 0 n =ᵐ[μ] D (n+1) - D n

def GaussianSnapshot (μ : Measure Ω) (Z : Process Ω) : Prop :=
  ∀ t, 0 ≤ t → ∀ x y, JointNormal μ (Z t x) (Z t y)

lemma WhiteNoise.pulse_orthogonal {B : ℝ → Ω → ℝ} (h : WhiteNoise μ B 1)
    (hj : ∀ x y, JointNormal μ (B x) (B y)) (N : ℕ) :
    ⟪pulse h.triple.U N,pulse h.triple.Z N⟫ = 0 := by
  have e (x y : ℝ) : ⟪h.triple.U x,h.triple.Z y⟫ = 0 := by
    simp only [triple,inner_cast,Function.comp_apply]
    exact Normal.orthogonal (h.marginal x) (h.marginal y) (fun t => by simpa using hj x y t 1)
  simp [pulse_pair,e]

lemma HeightControl.small (hc : HeightControl μ Z) (h : Stationary μ Z 1) {t : ℝ}
    (ht : 0 < t) :
    Tendsto (fun N => ‖pulse (h.white t ht.le).triple.Z N -
      pulse (h.white 0 le_rfl).triple.Z N‖) atTop (𝓝 0) := by
  obtain ⟨K,D,hD,hK,he⟩ := hc t ht
  let V := fun n => (hD n).toLp (D n)
  have hn (n) : ‖V n‖ ≤ Real.sqrt K := by
    apply Real.le_sqrt_of_sq_le
    rw [← real_inner_self_eq_norm_sq]
    simpa only [V,inner_cast,raw,sq] using hK n
  have hu (n : ℕ) :
      (h.white t ht.le).triple.Z n - (h.white 0 le_rfl).triple.Z n = V (n+1)-V n := by
    let A := (Normal.first_lp ((h.white t ht.le).marginal n))
    let B := (Normal.first_lp ((h.white 0 le_rfl).marginal n))
    change A.toLp _ - B.toLp _ = _
    unfold V
    rw [← MemLp.toLp_sub,← MemLp.toLp_sub]
    exact MemLp.toLp_congr _ _ (he n)
  have hs (n : ℕ) : ‖V n-V 0‖ ≤ 2*Real.sqrt K :=
    (norm_sub_le _ _).trans (by linarith [hn n,hn 0])
  simpa only [pulse,← smul_sub,← sum_sub_distrib,hu,sum_range_sub]
    using small_transfer (X:=fun n => V n-V 0) hs

lemma HeightControl.mixed (hc : HeightControl μ Z) (h : Stationary μ Z 1)
    (hj : GaussianSnapshot μ Z) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N => ⟪pulse (h.white t ht.le).triple.U N,pulse (h.white 0 le_rfl).triple.Z N⟫)
      atTop (𝓝 0) ∧
    Tendsto (fun N => ⟪pulse (h.white t ht.le).triple.Z N,pulse (h.white 0 le_rfl).triple.U N⟫)
      atTop (𝓝 0) := by
  let W := h.white t ht.le
  let V := h.white 0 le_rfl
  have he (B : ℝ → Ω → ℝ) (hB : WhiteNoise μ B 1) :
      Tendsto (fun N => ⟪pulse hB.triple.U N,pulse W.triple.Z N - pulse V.triple.Z N⟫)
        atTop (𝓝 0) := by
    have hs := (hc.small h ht).const_mul (Real.sqrt (budget (1:ℝ≥0)))
    rw [mul_zero] at hs
    refine squeeze_zero_norm' (Eventually.of_forall fun N => ?_) hs
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (Real.le_sqrt_of_sq_le (pulse_norm hB.triple.third N)) (norm_nonneg _))
  constructor
  · have hs := (he _ W).neg
    rw [neg_zero] at hs
    refine hs.congr' (Eventually.of_forall fun N => ?_)
    rw [inner_sub_right,W.pulse_orthogonal (hj t ht.le),zero_sub,neg_neg]
  · refine (he _ V).congr' (Eventually.of_forall fun N => ?_)
    rw [inner_sub_right,V.pulse_orthogonal (hj 0 le_rfl),sub_zero,real_inner_comm]

end Kpz.ModeExclusion
