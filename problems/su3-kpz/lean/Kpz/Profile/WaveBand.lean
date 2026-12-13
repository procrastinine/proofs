import Kpz.Profile.WaveDensity
import Kpz.Profile.WavePointwise
import Kpz.Profile.WaveKernel

/-!
# Moments of the two Green averages

The zeroth and first coefficients describe space and time. A bound
on the phase of each row yields second-moment estimates for both
averages. The same bound controls the real loss in a Poisson product.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


open Scatter.Cell

variable {C : Cutoff} {B M U k : ℝ} {j : Fin 2}

namespace JointRows

variable (J : JointRows hS q Q κ)

def Good (k : ℝ) : Prop :=
  ∀ᵐ r ∂rowMeasure d,
    (∫ z, J.loss (k,z) r ∂κ k) ≤ rawLoss k r ∧
    (∫ z, J.phase (k,z) r^2 ∂κ k) ≤ 2*rawLoss k r

def band (C : Cutoff) (j : Fin 2) (M : ℝ) (p : ℝ × Ω) :=
  Cut.weighted (rowMeasure d) (density C j M) J.phase p

def truncated (C : Cutoff) (j : Fin 2) (M U : ℝ) (p : ℝ × Ω) :=
  Cut.weighted ((rowMeasure d).restrict {r | r.2 ∈ Icc (-U) U})
    (density C j M) J.phase p

def damping (C : Cutoff) (j : Fin 2) (M : ℝ) (p : ℝ × Ω) :=
  Cut.weighted (rowMeasure d) (fun r => |density C j M r|) J.loss p

theorem measurable_band (C : Cutoff) (j : Fin 2) (M : ℝ) :
    Measurable (J.band C j M) :=
  measurable_weighted _ (measurable_density _ _ _) J.measurable_phase

theorem measurable_damping (C : Cutoff) (j : Fin 2) (M : ℝ) :
    Measurable (J.damping C j M) :=
  measurable_weighted _ (measurable_density _ _ _).abs J.measurable_loss

lemma phase_integrable (hb : UniformBounds C d B) (hm : 4 ≤ M)
    (j : Fin 2) (p : ℝ × Ω) :
    Integrable (fun r => density C j M r * J.phase p r) (rowMeasure d) :=
  integrable_weighted_at (density_integrable hb hm j)
    (fun _ => J.measurable_phase.comp measurable_prodMk_left) J.phase_bound p

lemma loss_integrable (hb : UniformBounds C d B) (hm : 4 ≤ M)
    (j : Fin 2) (p : ℝ × Ω) :
    Integrable (fun r => |density C j M r| * J.loss p r) (rowMeasure d) :=
  integrable_weighted_at (density_integrable hb hm j).abs
    (fun _ => J.measurable_loss.comp measurable_prodMk_left) J.loss_bound p

variable [IsMarkovKernel κ]

theorem good_ae (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0) :
    ∀ᵐ k ∂brillouin, J.Good k := J.simultaneous hh ht hq _

omit [NeZero d] [MeasurableSpace Ω] in
private lemma weighted_slice (ν : Measure (RowIndex d × ℝ))
    (b : RowIndex d × ℝ → ℝ) (g : ℝ × Ω → RowIndex d × ℝ → ℝ)
    (k : ℝ) (z : Ω) : Cut.weighted ν b g (k,z) =
      Cut.weighted ν b (fun w => g (k,w)) z := rfl

omit [IsMarkovKernel κ] in
lemma phase_bound_on_support {ν : Measure (RowIndex d × ℝ)}
    (hν : ν ≤ rowMeasure d) (hk : J.Good k) (C : Cutoff) (hm : 4 ≤ M) (j : Fin 2) :
    ∀ᵐ r ∂ν, density C j M r ≠ 0 →
      (∫ z, J.phase (k,z) r^2 ∂κ k) ≤ rowScale d M k^2 * (M+|r.2|)^2 := by
  filter_upwards [ae_mono hν hk] with r hr hn
  have hs := (density_support hm hn).2
  exact hr.2.trans (rawLoss_bound (by linarith : 1 ≤ M) k r (by linarith))

theorem interval_second {ν : Measure (RowIndex d × ℝ)} [SFinite ν]
    (hν : ν ≤ rowMeasure d) (hk : J.Good k)
    (hb : UniformBounds C d B) (hm : 4 ≤ M) (j : Fin 2)
    {A : ℝ} (ha : 0 < A)
    (hw : (∫ r, |density C j M r| * (M+|r.2|) ∂ν) ≤ A) :
    Integrable (fun z => (Cut.weighted ν (density C j M) J.phase (k,z))^2) (κ k) ∧
    (∫ z, (Cut.weighted ν (density C j M) J.phase (k,z))^2 ∂κ k) ≤
      (A*rowScale d M k)^2 := by
  have hi := (density_moment hb hm j (p := 1) (by decide)).1
  simp only [pow_one] at hi
  simp only [weighted_slice]
  exact weighted_second (ν := ν) (μ := κ k) (b := density C j M)
    (g := fun z => J.phase (k,z)) (Y := fun r => M+|r.2|) (C := A) (A := rowScale d M k)
    ((density_integrable hb hm j).mono_measure hν)
    ((measurable_const (a := M)).add measurable_snd.abs)
    (fun r => (by linarith : 1 ≤ M).trans (le_add_of_nonneg_right (abs_nonneg r.2)))
    (hi.mono_measure hν) ha hw (J.measurable_phase_at k) (fun z r => J.phase_bound (k,z) r)
    (J.phase_bound_on_support hν hk C hm j)

theorem band_second (hk : J.Good k)
    (hb : UniformBounds C d B) (hm : 4 ≤ M) (j : Fin 2) :
    Integrable (fun z => J.band C j M (k,z)^2) (κ k) ∧
    (∫ z, J.band C j M (k,z)^2 ∂κ k) ≤
      (densityConstant d B * windowConstant d * Dk k / M^j.val)^2 := by
  have h := (density_moment hb hm j (p := 1) (by decide)).2
  simp only [pow_one] at h
  have hm' := positive_scale hm
  have hc := densityConstant_pos hb
  obtain ⟨hi,he⟩ := J.interval_second le_rfl hk hb hm j (by positivity) h
  refine ⟨hi,he.trans_eq ?_⟩
  unfold rowScale
  field_simp

theorem tail_second (hk : J.Good k)
    (hb : UniformBounds C d B) (hm : 4 ≤ M) (hu : 0 < U) :
    Integrable (fun z => (J.band C 1 M (k,z) - J.truncated C 1 M U (k,z))^2) (κ k) ∧
    (∫ z, (J.band C 1 M (k,z) - J.truncated C 1 M U (k,z))^2 ∂κ k) ≤
      (densityConstant d B * windowConstant d * Dk k * M^2 / U^3)^2 := by
  let E : Set (RowIndex d × ℝ) := {r | r.2 ∈ Icc (-U) U}
  have he : MeasurableSet E := measurable_snd measurableSet_Icc
  have hs (p) : J.band C 1 M p - J.truncated C 1 M U p =
      Cut.weighted ((rowMeasure d).restrict Eᶜ) (density C 1 M) J.phase p := by
    apply sub_eq_iff_eq_add'.mpr
    exact (integral_add_compl he (J.phase_integrable hb hm 1 p)).symm
  simp only [hs]
  have hp := positive_scale hm
  have hc := densityConstant_pos hb
  obtain ⟨hi,h⟩ := J.interval_second (Measure.restrict_le_self (s := Eᶜ))
    hk hb hm 1 (by positivity) (density_tail hb hm hu)
  refine ⟨hi,h.trans_eq ?_⟩
  unfold rowScale
  ring

theorem damping_mean (hk : J.Good k)
    (hb : UniformBounds C d B) (hm : 4 ≤ M) (j : Fin 2) :
    Integrable (fun z => J.damping C j M (k,z)) (κ k) ∧
    (∫ z, J.damping C j M (k,z) ∂κ k) ≤
      densityConstant d B * windowConstant d ^ 2 * Dk k ^ 2 * M^2 / M^j.val := by
  obtain ⟨hi,he,hf⟩ := weighted_mean (μ := κ k)
    (density_integrable hb hm j).abs (J.measurable_loss_at k) (fun _ _ => J.loss_bound _ _)
  obtain ⟨h₁,h₂⟩ := density_moment hb hm j (p := 2) le_rfl
  refine ⟨hi,he.le.trans ?_⟩
  have h := integral_mono_ae hf (h₁.const_mul (rowScale d M k ^ 2)) ?_
  · apply h.trans
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans_eq
    have hp := positive_scale hm
    unfold rowScale
    field_simp
  filter_upwards [hk] with r hr
  by_cases hn : density C j M r = 0
  · rw [hn,abs_zero,zero_mul,zero_mul,mul_zero]
  rw [mul_left_comm (rowScale d M k ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h := rawLoss_bound (by linarith : 1 ≤ M) k r (by linarith [(density_support hm hn).2])
  have h' := hr.1
  linarith [show 0 ≤ rowScale d M k ^ 2 * (M + |r.2|)^2 by positivity]

end JointRows

end Kpz.Profile.Cut
