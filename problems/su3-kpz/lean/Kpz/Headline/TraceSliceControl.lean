import Kpz.Headline.TraceSliceBand

/-!
# Combining attenuation and the small-momentum bound

At a fixed momentum the translated window has two useful estimates.
Its attenuation is priced by the first absolute moment of the real
loss, whereas the variation around one uses the second moment of the
readout as well.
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


open Correlation Kpz.Transport

variable {k N e : ℝ} {C : Cutoff}

namespace Slice

variable (s : Slice e)

omit [NeZero d] [NeZero (d-1)] in
lemma price (hd : 10^250 ≤ d) (he : 0 < e) :
    s.penalty d + s.variance d ≤ (2*d/e)^6 := by
  have he' : e ≤ 1 := by linarith [s.lower,s.upper]
  have hd₀ : 1 ≤ (d:ℝ) := one hd
  have hm : 0 ≤ s.ε := s.positive.le
  have hu : s.ε+|s.b| ≤ 2 := by linarith [s.upper,s.shift]
  have h₁ : s.penalty d ≤ 360000000*d*2^2*(2/e+1/e) := by
    unfold penalty
    gcongr
    · exact s.spatial
    · exact s.temporal
    · exact s.lower
  have h₂ : s.variance d ≤
      2*(36000000:ℝ)^2*20*d*(2/e)^2*((2/e)^2+(1/e)^2) := by
    unfold variance
    rw [←sq_abs s.x, ←sq_abs (s.t/s.ε),abs_div,abs_of_pos s.positive]
    gcongr
    · exact s.lower
    · exact s.spatial
    · exact s.temporal
    · exact s.lower
  refine (add_le_add h₁ h₂).trans ?_
  have hm' : (10:ℝ)^20 ≤ d := le_trans (by norm_num) (large hd)
  field_simp
  have hpow : (10:ℝ)^20 ≤ (d:ℝ)^5 := hm'.trans (le_self_pow₀ hd₀ (by decide))
  linarith only [hpow,pow_le_one₀ he.le he' (n:=2),pow_le_one₀ he.le he' (n:=5)]

omit [IsMarkovKernel κ] in
lemma quantum_eq (J : JointRows hS q Q κ) (hw : Cell.Window C d ((d:ℝ)^14) s.ε N)
    (p : ℝ × Y) :
    s.quantum J hw.bounds N p =
      Complex.exp (-(displacedLoss J C s.ε N s.x s.t s.b p:ℂ) +
        (s.readout J C N p:ℂ)*Complex.I) :=
  displacedMean_eq J hw s.x s.t s.b p

omit [IsMarkovKernel κ] in
lemma measurable_quantum (J : JointRows hS q Q κ)
    (hw : Cell.Window C d ((d:ℝ)^14) s.ε N) :
    Measurable (s.quantum J hw.bounds N) := by
  rw [funext (s.quantum_eq J hw)]
  exact Complex.continuous_exp.measurable.comp
    (((Complex.continuous_ofReal.measurable.comp (measurable_displacedLoss J C _ _ _ _ _)).neg).add
      ((Complex.continuous_ofReal.measurable.comp (s.measurable_readout J C N)).mul_const _))

theorem control (hd : 10^250 ≤ d) (he : 0 < e) (hn : (2*d/e)^80000 ≤ N)
    (hc : Regular C d) (hC : Derivatives C) (hk : J.Good k) :
    Control (κ k) (fun y => s.quantum J (uniform_bound (large hd) hc) N (k,y))
      (fun y => s.readout J C N (k,y)) ((2*d/e)^6*(N^4*Dk k^2))
      (s.penalty d*(N^4*Dk k^2)) := by
  have hw := s.window hd he hn hc
  have hd' := s.wide hd he hn
  obtain ⟨ha,hb⟩ := displaced_mean_loss hd' hC hw hk s.x s.t s.b
  obtain ⟨hi,hu⟩ := s.second hw.scale hd' hC hk
  have hi' : Integrable (fun y => s.readout J C N (k,y)) (κ k) :=
    ((memLp_two_iff_integrable_sq
      ((s.measurable_readout J C N).comp measurable_prodMk_left).aestronglyMeasurable).mpr hi).integrable
      (by norm_num)
  have hp : (∫ y, displacedLoss J C s.ε N s.x s.t s.b (k,y) ∂κ k) ≤
      s.penalty d*(N^4*Dk k^2) := hb.trans_eq (by rw [penalty]; ring)
  have h := Control.of_exp ((s.measurable_quantum J hw).comp
      (measurable_prodMk_left (x:=k))) ha hi' hi
    (fun _ => displacedLoss_nonneg _ _ _ _ _ _ _ _) (fun _ => s.quantum_eq J hw _) hp hu
  refine h.mono ?_ le_rfl
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (s.price hd he) (by positivity : 0 ≤ N^4*Dk k^2))

end Slice
end Comparison
end Kpz.Headline.Static
