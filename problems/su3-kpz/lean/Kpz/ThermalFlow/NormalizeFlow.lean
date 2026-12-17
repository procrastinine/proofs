import Kpz.YangianRange.Original
import Kpz.YangianRange.Rotate
import Kpz.ThermalRegister.TestSite
import Kpz.ThermalFlow.GradedHierarchy
import Kpz.ThermalFlow.QuadraticHierarchy

/-!
# Choosing a normalized Lie metric for a finite-range Hamiltonian

Rescaling the generators multiplies the ordered charge by the
square of the scale if the physical observable is kept fixed.
Consequently the same bulk test supplies an expansion in the
rational hierarchy with the normalization used by the probes.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.ThermalCurrent Kpz.ThermalTransport
open scoped Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block Periodic RootConstruction

variable {N d m L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    {A : Obs d (m+1)} {F : ∀ L, Obs d L} {v : Fin N → ℝ}


variable {t : ℝ} (ht : t ≠ 0)

omit [NeZero d] in
lemma normalize_spin {P : Obs d L} (h : SpinInvariant V P) :
    SpinInvariant (Rescale.representation V ht) P := by
  intro a
  rw [Rescale.spin,sumSpin]
  simp only [loc_smul,← Finset.smul_sum]
  exact (h a).smul_right _

omit [NeZero d] in
lemma normalize_ordered (V : Rep G (Fin d)) (v : Fin N → ℝ) (L : ℕ) :
    ordered (Rescale.representation V ht) (V.act v) L =
      (t:ℂ)^2 • ordered V (V.act v) L := by
  rw [ordered,ordered]
  simp only [Rescale.spin,ad_smul_left,loc_smul,← Finset.smul_sum,
    smul_mul_assoc,Matrix.mul_smul]
  simp only [smul_smul]
  congr 1
  ring

lemma Represents.normalize (ha : Represents V A F) :
    Represents (Rescale.representation V ht) A F :=
  ⟨normalize_spin ht ha.spin,ha.invariant.mono (fun _ => normalize_spin ht),ha.ends⟩

lemma Represents.normalize_test (ha : Represents V A F) (hp : PairTest V F v) :
    PairTest (Rescale.representation V ht) F (t⁻¹ • v) := by
  apply ((ha.normalize ht).test_local _).mpr
  rw [Rescale.observable,normalize_ordered,map_smul]
  exact ((ha.test_local _).mp hp).smul _

lemma normalized_rows (Q : RationalSquare V) (hv : V.act v ≠ 0)
    (hs : GradedSite V ∨ ShortSite V) :
    Q.HierarchyResponses ∧ Q.HierarchyUpper := by
  rcases hs with hs | hs
  · obtain ⟨hu,hr⟩ := hs.hierarchy Q hv
    exact ⟨hr,hu⟩
  have hd := Kpz.Experiment.two_le_of_traceless hv (V.trace_act v)
  have hy : v ≠ 0 := fun h => hv (by rw [h,V.act_zero])
  obtain ⟨h,_⟩ := ShortSite.rows (S:=(Q.test v).setting hd Q.herm Q.invariant hy two_ne_zero) hs
  exact ⟨h.hierarchy Q,h.hierarchy_upper Q⟩

set_option maxHeartbeats 800000 in
theorem Represents.normalized (ha : Represents V A F) (hh : Aᴴ = A)
    (hz : ntr A = 0) (hv : V.act v ≠ 0) (hp : PairTest V F v) (hn : ¬ Ends F) :
    ∃ (t : ℝ) (ht : 0 < t) (Q : RationalSquare (Rescale.representation V ht.ne')),
      Q.HierarchyResponses ∧ Q.HierarchyUpper ∧
      ∃! c : Flows, c ≠ 0 ∧ width c ≤ m+1 ∧
        Ends (fun L => F L - combination (Density Q) L c) := by
  obtain ⟨H,σ,hσ,hi,hH,hT⟩ := ha.local_bond hh hz hv hp hn
  have hy : v ≠ 0 := fun h => hv (by rw [h,V.act_zero])
  have hd := Kpz.Experiment.two_le_of_traceless hv (V.trace_act v)
  obtain ⟨t,ht,hs⟩ := rows_of_test hd hH hi hy hσ.ne' hT
  have hv' : (Rescale.representation V ht.ne').act (t⁻¹ • v) ≠ 0 := by
    rw [Rescale.observable]; exact hv
  obtain ⟨Q,c,hc,hu⟩ := ((ha.normalize ht.ne').nontrivial_iff hh hz hv' hn).mp
    (ha.normalize_test ht.ne' hp)
  obtain ⟨hr,hq⟩ := normalized_rows Q hv' hs
  refine ⟨t,ht,Q,hr,hq,c,⟨?_,hc⟩,fun c' h => hu c' h.2⟩
  rintro rfl
  exact hn (hc.2.congr (Eventually.of_forall fun _ => by rw [map_zero,sub_zero]))

end Kpz.Yangian.Range
