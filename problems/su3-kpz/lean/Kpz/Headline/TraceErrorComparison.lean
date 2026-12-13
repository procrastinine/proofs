import Kpz.Headline.TraceGreenEndpoint
import Kpz.Headline.TraceFirstComparison

/-!
# A bound on the first spatial difference from the row defect

Only one family of estimates for the harmonic defect is needed.
The finite lattice size can depend on the width of the cutoff.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ComplexConjugate NNReal ProbabilityTheory

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Gauge Kpz.LaxFamily Angular.RankOne

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [Nonempty X] {D : Cut Ω} {d : ℕ} [NeZero d] [NeZero (d-1)]
  {Q q : Matrix (Fin d) (Fin d) ℂ}
  {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {u : SignedLaw X}
  {A P T : Ω → ℝ} {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}
  {J : JointRows hS q Q κ}


namespace Comparison

open Kpz.Profile.Cut.JointRows

open Kpz.Transport

variable {G : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {h x M c : ℝ}

def ErrorScales (J : JointRows hS q Q κ) (c h M : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → e ≤ h → ∃ N, (2*d/e)^80000 ≤ N ∧
    Errors J (c*(h/e)^(1/4:ℝ)) e N (M*(h/e)^(1/4:ℝ))

theorem first_comparison_of_errors (H : Model D F q) (hf : Version D F G)
    (hs : Translated D G smoothCutoff) (ht : TemporalEstimate D G smoothCutoff)
    (J : JointRows hS q (normalizedProbe q) κ)
    (hd : 10^250 ≤ d) (hk : 1 ≤ c) (hh : 0 < h) (hu : h ≤ 1/(16*(d:ℝ)))
    (hM : 1 ≤ M) (hm : M ≤ 1/h) (hx : x ∈ Icc (0:ℝ) 5)
    (hE : ErrorScales J c h M) :
    |D.limitNorm x^2 - D.norm h x^2| ≤
      304/M+M*(72*(1000*c)+4*(10^4*c*log (1/h))+304*10^10)*d*h := by
  have hv : h ≤ 1/16 := hu.trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith [one hd]))
  have hw : 5 ≤ 1/h := (le_div_iff₀ hh).mpr (by linarith)
  have hk' := zero_le_one.trans hk
  have hl := Real.log_nonneg (show 1 ≤ 1/h by linarith)
  have hc := regular_smooth (large hd)
  have Hs (u v : ℝ) (ha : |u| ≤ 2/h) (hb : |v| ≤ 1) :
      StepBound J smoothCutoff (1000*c) h M u v :=
    StepBound.of_errors hd hc hk' le_rfl hh (by linarith) ha hb
      (fun e he hu => hE e he (by linarith))
  obtain ⟨N,hn,he⟩ := hE h hh le_rfl
  simp only [div_self hh.ne',Real.one_rpow,mul_one] at he
  refine first_comparison H hf hs ht J hc derivatives_smooth hd (by positivity)
    (by positivity) hh hu hM hm hx (Hs _ _ ?_ (by norm_num)) (Hs _ _ ?_ (by norm_num))
    (Hs _ _ ?_ (by norm_num)) (JoinBound.of_errors hd hc derivatives_smooth hk le_rfl hh hu hn he x)
  · rw [abs_of_nonneg hx.1]
    linarith only [hx.2,hw,show 2/h = 2*(1/h) by ring]
  · rw [abs_of_nonneg (add_nonneg hx.1 (by positivity))]
    linarith only [hx.2,hw,show 2/h = 2*(1/h) by ring]
  rw [abs_div,abs_neg,abs_one,abs_of_pos hh]
  gcongr
  norm_num

end Comparison
end Kpz.Headline.Static
