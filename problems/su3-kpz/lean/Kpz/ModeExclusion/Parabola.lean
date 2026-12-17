import Kpz.ModeExclusion.Moments

/-!
# Localization under a parabolic penalty

The random part of the variational formula is controlled on unit
intervals. A tenth moment with Brownian growth suffices to put the
probability of a remote maximizer below a constant times the inverse
twelfth power of the scaled distance. No choice of maximizer is used.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}

/-- On each unit annulus the tenth power of the fluctuations has a
measurable majorant with the indicated first moment. -/
def Envelope (μ : Measure Ω) (F : Ω → ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ j : ℕ, ∃ M : Ω → ℝ, Measurable M ∧ Integrable M μ ∧
    (∫ ω, M ω ∂μ) ≤ C*((j:ℝ)+1)^5 ∧
    ∀ᵐ ω ∂μ, ∀ s : ℝ, j ≤ |s| → |s| ≤ j+1 → (F ω s)^10 ≤ M ω

def excursion (C : ℝ) : ℝ := 2^8 * C * ∑' j : ℕ, 1 / ((j:ℝ)+1)^3

private lemma prob_union {E : ℕ → Set Ω} {a : ℕ → ℝ} (hs : Summable a)
    (h : ∀ j, μ.real (E j) ≤ a j) : μ.real (⋃ j, E j) ≤ ∑' j, a j := by
  have he : μ (⋃ j, E j) ≤ ENNReal.ofReal (∑' j, a j) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun i => measureReal_nonneg.trans (h i)) hs]
    refine (measure_iUnion_le E).trans (tsum_le_tsum fun j => ?_)
    exact (ENNReal.ofReal_toReal (measure_ne_top μ (E j))).symm.le.trans
      (ENNReal.ofReal_le_ofReal (h j))
  exact (ENNReal.toReal_mono (by simp) he).trans (ENNReal.toReal_ofReal
    (tsum_nonneg fun i => measureReal_nonneg.trans (h i))).le

private lemma power_cost {s R M j : ℝ} (hr : 1 ≤ R) (hs : R ≤ |s|)
    (hj : 0 ≤ j) (hj' : j ≤ |s|) (hf : s^2 ≤ M) :
    R^12 * (j+1)^8 / 2^8 ≤ M^10 := by
  have h : j+1 ≤ 2*|s| := by linarith
  calc
    _ ≤ |s|^12 * (2*|s|)^8 / 2^8 := by gcongr
    _ = (s^2)^10 := by
      rw [Even.pow_abs (by decide : Even 12),mul_pow,Even.pow_abs (by decide : Even 8)]
      ring
    _ ≤ M^10 := by gcongr

namespace Envelope

variable {F G : Ω → ℝ → ℝ} {C D : ℝ}

omit [IsProbabilityMeasure μ] in
lemma add (hf : Envelope μ F C) (hg : Envelope μ G D) :
    Envelope μ (fun ω x => F ω x + G ω x) (2^9 * (C+D)) := by
  intro j
  obtain ⟨A,hA,ai,ha,ha'⟩ := hf j
  obtain ⟨B,hB,bi,hb,hb'⟩ := hg j
  refine ⟨fun ω => 2^9*(A ω + B ω), (hA.add hB).const_mul _,
    (ai.fun_add bi).const_mul _,?_,?_⟩
  · rw [integral_const_mul,integral_add ai bi]
    linarith
  · filter_upwards [ha',hb'] with ω a b x hx hy
    refine (Even.add_pow_le (by decide : Even 10)).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add (a x hx hy) (b x hx hy)) (by positivity)

omit [IsProbabilityMeasure μ] in
lemma neg (hf : Envelope μ F C) : Envelope μ (fun ω x => -(F ω x)) C := by
  simpa only [Envelope,Even.neg_pow (by decide : Even 10)] using hf

theorem remote (hf : Envelope μ F C) {R : ℝ} (hr : 1 ≤ R) :
    ∃ E : Set Ω, MeasurableSet E ∧ R^12 * μ.real E ≤ excursion C ∧
      ∀ᵐ ω ∂μ, ω ∉ E → ∀ s, R ≤ |s| → F ω s < s^2 := by
  choose M hm hi he hu using hf
  have hp : 0 < R := by linarith
  let E := fun j : ℕ => {ω | R^12 * ((j:ℝ)+1)^8 / 2^8 ≤ M j ω}
  refine ⟨⋃ j, E j,MeasurableSet.iUnion fun j => measurableSet_le measurable_const (hm j),
    ?_,?_⟩
  · have hs : Summable fun j : ℕ => 1 / ((j:ℝ)+1)^3 := by
      simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
        (by decide : 1 < 3))
    have h (j : ℕ) :
        μ.real (E j) ≤ 2^8*C/R^12 * (1 / ((j:ℝ)+1)^3) := by
      have h₀ : 0 ≤ᵐ[μ] M j := (hu j).mono fun ω hw =>
        (show 0 ≤ F ω (j:ℝ)^10 by positivity).trans
          (hw j (by simp) (by simp))
      have hw : R^12 * ((j:ℝ)+1)^8 / 2^8 * μ.real (E j) ≤ C*((j:ℝ)+1)^5 :=
        (mul_meas_ge_le_integral_of_nonneg h₀ (hi j) _).trans (he j)
      apply le_of_mul_le_mul_left _ (by positivity : 0 < R^12 * ((j:ℝ)+1)^8 / 2^8)
      refine hw.trans (le_of_eq ?_)
      field_simp
    refine (mul_le_mul_of_nonneg_left (prob_union (hs.mul_left _) h) (by positivity :
        0 ≤ R^12)).trans (le_of_eq ?_)
    rw [tsum_mul_left,excursion]
    field_simp
  · filter_upwards [ae_all_iff.mpr hu] with ω hw hω s hR
    by_contra! hf'
    apply hω
    let j := ⌊|s|⌋₊
    have hj : (j:ℝ) ≤ |s| := Nat.floor_le (abs_nonneg _)
    exact Set.mem_iUnion.mpr ⟨j,(power_cost hr hR (by positivity : 0 ≤ (j:ℝ)) hj hf').trans
      (hw j s hj (Nat.lt_floor_add_one _).le)⟩

end Envelope
end Kpz.ModeExclusion
