import Kpz.Profile.ScatterGaugeTemporalIncrement
import Kpz.Profile.ScatterGaugePhaseControl

/-!
# The exponentiated temporal shear

Centering the signed residual by its exact auxiliary variance produces
an exponentiated translation on each spectral fibre. Only the small
momentum zone needs a lifted comparison.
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

def angular (J : JointRows hS q Q κ) (C : Cutoff) (a : Fin (d-1))
    (e : Fin m → ℝ) (N s : ℝ) (w : ℝ × Ω) :=
  (∑ i, increment J C a (N*e i) (e i) s w)/m

def coefficient (C : Cutoff) (a : Fin (d-1)) (e : Fin m → ℝ) (N s : ℝ) :=
  (∑ i, component C a (N*e i) (e i) s)/m

def chordShift (N b : ℝ) (w : ℝ × Ω) := b*N^2*(Abel.phase w.1).im

def linearShift (N b : ℝ) (w : ℝ × Ω) := -(b*N^2*w.1)

lemma chord_measurable (N b : ℝ) : Measurable (chordShift (Ω := Ω) N b) := by
  unfold chordShift
  simp_rw [Abel.phase_exp]
  fun_prop

lemma linear_measurable (N b : ℝ) : Measurable (linearShift (Ω := Ω) N b) := by
  unfold linearShift
  fun_prop

lemma increment_measurable (J : JointRows hS q Q κ) (C : Cutoff) (a : Fin (d-1)) (M ε s : ℝ) :
    Measurable (increment J C a M ε s) := by
  have hm : Measurable (fun w : (ℝ × Ω) × Place => residual C d ε s w.2 *
      J.phase w.1 (timeMark a M w.2)) := ((residual_measurable C d ε s).comp measurable_snd).mul
        (J.measurable_phase.comp
          (measurable_fst.prodMk ((measurable_timeMark a M).comp measurable_snd)))
  exact (hm.stronglyMeasurable.integral_prod_right'.measurable).div_const _

lemma angular_measurable (J : JointRows hS q Q κ) (C : Cutoff) (a : Fin (d-1))
    (e : Fin m → ℝ) (N s : ℝ) : Measurable (angular J C a e N s) :=
  (Finset.measurable_fun_sum Finset.univ
    fun i _ => increment_measurable J C a (N*e i) (e i) s).div_const _

lemma angular_linearization (J : JointRows hS q Q κ) (C : Cutoff) (a : Fin (d-1))
    (f : Family e η) (hs : |s| ≤ 1) (hn : 0 < N) (w : ℝ × Ω)
    (hM : ∀ i, 8 ≤ N*e i ∧ (d:ℝ) ≤ N*e i) :
    averageRaw J C a e N s w = -(angular J C a e N s w) +
      chordShift N (coefficient C a e N s) w := by
  rw [average_value J C a f hs hn w hM,angular,coefficient,chordShift,
    Finset.sum_add_distrib,Finset.sum_neg_distrib,←Finset.sum_mul,←Finset.sum_mul]
  ring

lemma angle_bounded {f g : ℝ × Ω → ℝ} 
    (κ : Kernel ℝ Ω) [IsMarkovKernel κ] (k : ℝ) (u : ℝ → ℝ)
    (h : ∀ w, -f w + g w = u w.1) :
    fibreError κ (signalPhase f) (signalPhase g) k ≤ u k^2 := by
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (integrable_const (u k^2)) (.of_forall fun z => ?_)).trans_eq (by simp)
  change ‖signalPhase f (k,z) - signalPhase g (k,z)‖^2 ≤ u k^2
  rw [signalPhase,signalPhase,unit_abel,unit_abel,←sq_abs (u k)]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  exact (Abel.phase_lipschitz _ _).trans_eq (by rw [sub_neg_eq_add,h (k,z)])

end Kpz.Profile.Gauge.Shear
