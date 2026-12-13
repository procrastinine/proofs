import Kpz.Profile.ScatterGaugeTimeLimit
import Kpz.Profile.ScatterGaugePhaseAddition

/-!
# Shearing the actual time coefficient

The density used in the moving lists is the continuum time density
with a rapidity cutoff in physical units. Its signed phase after the
Möbius change of variables converges in cut variance to physical time
one followed by translation through −4s in macroscopic coordinates.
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

def displaced (J : JointRows hS q Q κ) (C : Cutoff) (a : Fin (d-1))
    (N ε s : ℝ) (w : ℝ × Ω) :=
  ∫ p in upper, source C d ε p * J.phase w (timeMark a (N*ε) (move (s*ε) p))

def movingTime (J : JointRows hS q Q κ) (C : Cutoff) (e : Fin m → ℝ)
    (N s : ℝ) (w : ℝ × Ω) :=
  ∑ i, ∑ a : Fin (d-1), displaced J C a N (e i) s w / (m*e i^3)

def movingTarget (J : JointRows hS q Q κ) (N s : ℝ) (w : ℝ × Ω) :=
  N^3*J.ω w + 4*s*N^2*w.1

lemma displaced_eq (J : JointRows hS q Q κ) (C : Cutoff) (a : Fin (d-1))
    (he : 0 < ε) (hε : ε ≤ 1/128) (hs : |s| ≤ 1) (N : ℝ) (w : ℝ × Ω) :
    displaced J C a N ε s w = phaseIntegral J a (N*ε) (unitWeight C d) w +
      ε*(∫ p in upper, residual C d ε s p * J.phase w (timeMark a (N*ε) p)) := by
  have hi := phaseIntegral_exists J a (N*ε) (unit_integrable C d) w
  have hr := residual_phase_integrable J C a he hε hs (N*ε) w
  rw [displaced,phaseIntegral,←integral_const_mul,←integral_add hi (hr.const_mul _)]
  rw [substitute (-s*ε) (fun p => source C d ε p *
    J.phase w (timeMark a (N*ε) (move (s*ε) p)))]
  refine setIntegral_congr_fun measurable_upper fun p hp => ?_
  have hi' : move (s*ε) (move (-s*ε) p) = p := by simpa only [neg_mul,neg_neg] using undo (-s*ε) hp
  rw [hi',residual,transported,unitWeight]
  have h := den_pos (-s*ε) hp
  field_simp
  ring

lemma movingTime_eq (J : JointRows hS q Q κ) (C : Cutoff)
    (f : Family e η) (hs : |s| ≤ 1) (N : ℝ) (w : ℝ × Ω) :
    movingTime J C e N s w = meanTime J C e N w + shearPhase J C e N s w := by
  have hm := f.count_pos
  unfold movingTime meanTime shearPhase oneTime angular
  simp_rw [Finset.sum_div]
  rw [Finset.sum_comm (f := fun (a : Fin (d-1)) (i : Fin m) =>
    increment J C a (N*e i) (e i) s w / (m:ℝ)),←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he := f.pos i
  rw [displaced_eq J C a he ((f.small i).trans f.limit) hs,increment]
  field_simp

theorem moving_limit [NeZero (d-1)] (C : Cutoff) (hs : |s| ≤ 1) (j : Fin n)
    (J : JointRows hS (S.V.T j) (normalizedProbe (S.V.T j)) κ)
    (hJ : J.Physical) (hP : S.h = swapM) :
    PhaseLimit κ stages lattice
      (fun z => movingTime J C (widths z) (lattice z) s)
      (fun z => movingTarget J (lattice z) s) := by
  have ht := time_limit hJ hP (S.V.herm j) (S.V.trace_T j) (basis_charge S j).2 C
  refine (ht.add (translation_limit C hs j J)).congr ?_ (.of_forall fun z => ?_)
  · filter_upwards [stage_ok d] with z hz
    exact funext fun w => (movingTime_eq J C hz.1 hs (lattice z) w).symm
  funext w
  rw [freeTime,linearShift,movingTarget]
  ring

end Kpz.Profile.Gauge.Shear
