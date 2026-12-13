import Kpz.Profile.ScatterGaugeTemporalChord

/-!
# Replacing the momentum chord by momentum

On bounded scaled momenta the rounding error and the error from the
sine function are both measured relative to a single momentum chord.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N M T u x t k s B : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {C : Cutoff} {a : Fin (d-1)} {p : Place}
  {e : Fin m → ℝ} {i : Fin m}

variable {a₀ b₀ : ℝ}

lemma chord_offset (hn : 0 < N) (ht : 0 < T) (ht' : T ≤ N^2)
    (hk : |k| ≤ T/N^2) :
    |-(a₀*N^2*(Abel.phase k).im) + -(b₀*N^2*k)| ≤
      2*(|a₀| *(T/N^2)+|b₀-a₀|)*N^2*Dk k := by
  have hp := hk.trans ((div_le_one (by positivity)).mpr ht')
  have he : |k| ≤ 2*Dk k := by
    have h₀ : |k|^3 ≤ |k| := pow_le_of_le_one (abs_nonneg _) hp (by decide)
    linarith only [h₀,abs_nonneg k,Dk_ge k (hp.trans (by norm_num))]
  have h₁ : |(Abel.phase k).im+k| ≤ T/N^2*|k| :=
    (Abel.phase_linear hp).trans (((by rw [←sq_abs,sq]) :
      k^2 = |k| *|k|).trans_le (mul_le_mul_of_nonneg_right hk (abs_nonneg _)))
  rw [show -(a₀*N^2*(Abel.phase k).im) + -(b₀*N^2*k) =
    -(a₀*N^2*((Abel.phase k).im+k)+(b₀-a₀)*N^2*k) by ring,abs_neg]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_of_nonneg (sq_nonneg N)]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) le_rfl).trans ?_
  convert mul_le_mul_of_nonneg_left he
    (show 0 ≤ (|a₀| *(T/N^2)+|b₀-a₀|)*N^2 by positivity) using 1 <;> ring

theorem offset_estimate (κ : Kernel ℝ Ω) [IsMarkovKernel κ] (a₀ b₀ : ℝ)
    (hn : 0 < N) (ht : 0 < T) (ht' : T ≤ N^2) :
    PhaseEstimate κ N (chordShift N a₀) (linearShift N b₀)
      (2*(2*(|a₀| *(T/N^2)+|b₀-a₀|))^2*T+16/T) := by
  have hf := chord_measurable (Ω := Ω) N a₀
  have hg := linear_measurable (Ω := Ω) N b₀
  refine (fun h : _ ∧ _ => ⟨hf,hg,h.1,h.2⟩) (cutError (signal_unimodular hf)
    (signal_unimodular hg) ht hn (sq_nonneg _) ?_)
  filter_upwards with k hk
  refine (angle_bounded (f := chordShift N a₀) (g := linearShift N b₀) κ k
    (fun k => -(a₀*N^2*(Abel.phase k).im)+ -(b₀*N^2*k)) (fun _ => rfl)).trans ?_
  rw [←sq_abs (-(a₀*N^2*(Abel.phase k).im)+_)]
  exact (pow_le_pow_left₀ (abs_nonneg _) (chord_offset hn ht ht' hk) 2).trans_eq (by ring)

end Kpz.Profile.Gauge.Shear
