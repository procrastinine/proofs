import Gacs.DetectionWindows

/-!
# Combining the amplitude integral and the waiting estimate

The output space can have a continuous clock coordinate as well as a
record of measurements. The hypotheses identify the squared norms at
fixed insertion times with a run of the sector equation. The conclusion
bounds the count moment after the amplitudes have been integrated.
-/

noncomputable section

open Finset Real MeasureTheory

namespace Gacs.Detection

variable {I X C Ω E : Type*} [Fintype I] [Fintype X] [Fintype C] [DecidableEq C]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]

def bill (γ : ℝ) (q u : Ω → I → ℝ) (v : Ω → (I → ℝ) → E) (ω : Ω) (s : I → ℝ) :=
  exp (elapsed (fun i => γ/2 * q ω i) (u ω) s) * ‖v ω s‖ ^ 2

def count (q : Ω → I → ℝ) (v : Ω → (I → ℝ) → E) (ω : Ω) :=
  (∏ i, q ω i) * ‖∫ s, v ω s‖ ^ 2

/-- The first-detection bound for the terms with one insertion per group.
The integration region `W` is the product of the allowed insertion intervals
or any smaller measurable region. -/
theorem first_reads (μ : Measure Ω) [SFinite μ] (γ : ℝ) (hγ : 0 < γ)
    (q u : Ω → I → ℝ) (v : Ω → (I → ℝ) → E)
    (W : Set (I → ℝ)) (hW : MeasurableSet W) (hw : volume W < ⊤)
    (hq : ∀ ω i, 0 < q ω i) (hv : ∀ ω, Integrable (v ω))
    (hr : ∀ ω s, ¬ s ≤ u ω → v ω s = 0)
    (ho : ∀ ω s, s ∉ W → v ω s = 0)
    (hb : ∀ ω, Integrable (bill γ q u v ω))
    (hi : Integrable (Function.uncurry (bill γ q u v)) (μ.prod volume))
    (hc : Integrable (count q v) μ)
    (d : X → ℕ) (hd : ∀ x, d x ≤ Fintype.card I)
    (system : ∀ s ∈ W, ∃ start stop : X → ℝ,
      Run C d γ start stop ∧ (∀ x, 0 ≤ start x) ∧ (∀ x, 0 ≤ stop x) ∧
      (∑ x, start x) ≤ 1 ∧
      (∫ ω, bill γ q u v ω s ∂μ) = ∑ x, stop x) :
    (∫ ω, count q v ω ∂μ) ≤ volume.real W * (4/γ) ^ Fintype.card I := by
  let b := (γ/2)^Fintype.card I
  let k := (2:ℝ)^Fintype.card I
  have row (ω : Ω) : b * count q v ω ≤ ∫ s, bill γ q u v ω s := by
    have hh (i : I) : 0 < γ/2 * q ω i := mul_pos (by positivity) (hq ω i)
    have e := recorded hh (u ω) (v ω) (hv ω) (hr ω) (hb ω)
    rw [prod_mul_distrib, prod_const, card_univ, mul_assoc] at e
    exact e
  have col (s : I → ℝ) :
      (∫ ω, bill γ q u v ω s ∂μ) ≤ W.indicator (fun _ => k) s := by
    by_cases hs : s ∈ W
    · obtain ⟨a,z,run,ha,hz,ht,he⟩ := system s hs
      rw [he, Set.indicator_of_mem hs]
      exact run.waiting hγ.le ha hz ht _ hd
    · simp [bill, fun ω => ho ω s hs, hs]
  have bound₁ := integral_mono (hc.const_mul b) hi.integral_prod_left row
  rw [integral_const_mul] at bound₁
  have ik : Integrable (W.indicator (fun _ => k)) :=
    (integrable_indicator_iff hW).mpr (integrableOn_const hw.ne)
  have bound₂ := integral_mono hi.integral_prod_right ik col
  have ex := integral_integral_swap (f := bill γ q u v) hi
  change (∫ s, ∫ ω, bill γ q u v ω s ∂μ) ≤ _ at bound₂
  rw [integral_indicator_const _ hW, smul_eq_mul] at bound₂
  have hb' : 0 < b := by unfold b; positivity
  apply (mul_le_mul_iff_right₀ hb').mp
  refine (bound₁.trans (ex.le.trans bound₂)).trans_eq ?_
  unfold b k
  rw [mul_left_comm, ← mul_pow]
  congr 2
  field_simp
  ring

end Gacs.Detection
