import Kpz.Profile.ScatterGaugeLaw
import Kpz.Profile.ScatterGaugeDeviation

/-!
# Quantum and classical costs for a finite superposition

A single inverse separation applies to the combined list, including
pairs taken from different widths. The classical cost then gives a
common reference value at every sufficiently large lattice scale.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge
open Scatter Cut

variable {X Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {a b : FiniteMeasure X} {N R D E : ℝ}
variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {J : JointRows hS q Q κ} {F G : ℝ × Ω → X → ℂ} {δ H : ℝ}
  [Nonempty X] {u v : SignedLaw X}

def listBudget (D H N δ : ℝ) :=
  H / N^(δ/2) * (momentConstant 18 + 3) * (1+D)^18

structure TestScale (N δ : ℝ) : Prop where
  scale : 1 ≤ N
  lower : 1 ≤ N^δ
  upper : N^δ ≤ N
  rate : (N^δ)^15*N^(-(1/6:ℝ)) ≤ (N^(δ/2))⁻¹

theorem test_scale : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℝ in atTop, TestScale N δ := by
  obtain ⟨δ,hδ,_,h⟩ := separation_exponent (by norm_num : (0:ℝ) < 1/6) 15
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with N hn hN
  exact ⟨hN,hn.1,by linarith [hn.2.1],hn.2.2⟩

structure LawBudget (Q : Matrix (Fin d) (Fin d) ℂ) (H : ℝ) : Prop where
  one : 1 ≤ H
  quantum : (d:ℝ)/4 ≤ H
  classical : probeWeight Q^2/2 ≤ H
  comparison : costConstant Q ≤ H

theorem SignedLaw.Realization.estimate (ha : u.Realization J F N (N^δ) D) (hD : 1 ≤ D)
    (h : TestScale N δ) (hh : LawBudget Q H) :
    Integrable (deviation (u.mean F)) (brillouin ⊗ₘ κ) ∧
      |expense κ N (u.mean F)-u.cost Q| ≤ listBudget D H N δ := by
  have hn := zero_lt_one.trans_le h.scale
  have hc := zero_lt_one.trans_le hh.one
  obtain ⟨A,W,hm,hw,hr,he⟩ := ha.matching
  have hr' := hm.rowBound J.hermitian J.traceless h.scale hh.quantum ha.measurable ha.unit
  obtain ⟨hi,hq⟩ := expense_law hr' u.ρ.mass u.ρ.normalize
  refine ⟨hi,?_⟩
  rw [SignedLaw.mean,hq,SignedLaw.cost]
  refine hw.average (p := 14) (zero_lt_one.trans_le h.lower) h.upper hD
    (H := N^(δ/2)) (by positivity) (by rw [← Real.rpow_mul_natCast hn.le];norm_num)
    hc (hr'.quantum_integrable _ _).aemeasurable
    (measurable_classicalSample ha.active hm.sign ha.heights hw.rapidity ha.widths Q).aemeasurable
    (.of_forall (hr'.cost_le hn hc)) (.of_forall (fun s =>
      classicalSample_size s hh.classical (fun _ => ha.small _))) ?_
  filter_upwards with s hs
  have hg := geometry_off_excluded u.l hs h.lower h.upper
    (fun x hx => ⟨ha.small x,hr x hx⟩)
  have hc' := rectangleMatch_of_sparse_cut A u.B u.P u.a u.l Q
    (fun i => hm.upper (s.2 i.val)) (fun i => he _ (matched_off_excluded hs i))
      hg J.traceless (hm.identities J.hermitian J.traceless hg.scale_pos)
  refine (hc'.error J.hermitian J.traceless hr' hc.le hh.comparison).trans ?_
  rw [mul_assoc _ ((N^δ)^15),div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left h.rate (by positivity)

theorem SignedLaw.Realization.estimate_pair (ha : u.Realization J F N (N^δ) D)
    (hb : v.Realization J G N (N^δ) E) (hD : 1 ≤ D+E)
    (h : TestScale N δ) (hh : LawBudget Q H) :
    Integrable (deviation (u.mean F * v.mean G)) (brillouin ⊗ₘ κ) ∧
      |expense κ N (u.mean F * v.mean G)-(u.both v).cost Q| ≤ listBudget (D+E) H N δ := by
  have he := (ha.both hb).estimate hD h hh
  rw [ha.mean_both hb] at he
  exact he

end Kpz.Profile.Gauge
