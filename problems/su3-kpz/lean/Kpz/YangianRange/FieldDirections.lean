import Kpz.YangianRange.FieldRemoval

/-!
# The passing directions are precisely a field centralizer

If one nonzero spin passes the bulk criterion, there is a unique
uniform Lie field whose subtraction restores full invariance.
Every Lie spin commuting with this field passes the test, and no
other spin does. Passing in every direction is therefore equivalent
to absence of the field.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {A : Obs d (m+1)} {F : ∀ L, Obs d L} {v w w' : Fin N → ℝ}

omit [NeZero d] in
private lemma central_field_zero {Z : One d} (hz : Z ∈ lieImage V)
    (h : ∀ a, Commute Z (V.T a)) : Z = 0 := by
  have e := Tensor.casimir hz
  simp only [ad_eq_zero (h _).symm.eq,map_zero,Finset.sum_const_zero] at e
  exact (smul_eq_zero.mp e.symm).resolve_left (Complex.ofReal_ne_zero.mpr G.Cadj_pos.ne')

lemma unique_field (hv : V.act v ≠ 0)
    (hw : ∀ᶠ L in atTop, SpinInvariant V (F L - sumSpin (V.act w) L))
    (hw' : ∀ᶠ L in atTop, SpinInvariant V (F L - sumSpin (V.act w') L)) : w = w' := by
  obtain ⟨L,hL,hw,hw'⟩ := ((eventually_ge_atTop 1).and (hw.and hw')).exists
  apply V.act_injective (Crossing.metric_ne hv)
  apply sub_eq_zero.mp
  apply central_field_zero ((lieImage V).sub_mem (act_mem V w) (act_mem V w'))
  intro b
  have h : Commute (Coproduct.spin d L (V.act w - V.act w')) (Coproduct.spin d L (V.T b)) := by
    have e := (hw' b).sub_left (hw b)
    rw [map_sub,Coproduct.spin_apply,Coproduct.spin_apply,Coproduct.spin_apply]
    simpa only [sub_sub_sub_cancel_left] using e
  have hm := ad_eq_zero h.eq
  rw [Coproduct.spin_ad,Coproduct.spin_apply] at hm
  let X := adM (V.act w - V.act w') (V.T b)
  have hx : ntr X = 0 := ntr_comm_zero _ _
  have he : ms (sumSpin X L) = (L:ℝ) * ms X := ms_sites hx id Function.injective_id
  rw [show sumSpin X L = 0 from hm,ms_zero] at he
  exact sub_eq_zero.mp (ms_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (by positivity)))

theorem PairTest.directions (ht : PairTest V F v) (hv : V.act v ≠ 0)
    (he : Ends (fun L => F L - interval A L)) (hh : Aᴴ = A) (hz : ntr A = 0) :
    ∃! w : Fin N → ℝ, (∀ᶠ L in atTop, SpinInvariant V (F L - sumSpin (V.act w) L)) ∧
      ∀ y, PairTest V F y ↔ Commute (V.act w) (V.act y) := by
  obtain ⟨w,B,_,_,_,_,hr,hs⟩ := ht.remove_field hv he hh hz
  have hv' : v ≠ 0 := fun h => hv (h.symm ▸ V.act_zero)
  refine ⟨w,⟨hr.invariant,fun y => ?_⟩,fun _ h => unique_field hv h.1 hr.invariant⟩
  constructor
  · intro hy
    by_cases hy' : V.act y = 0
    · rw [hy']; exact Commute.zero_right _
    obtain ⟨w',_,hm,_,_,_,hr',_⟩ := hy.remove_field hy' he hh hz
    rw [unique_field hv hr.invariant hr'.invariant]
    exact hm
  intro hm
  exact (pair_sub_field hm).mp (hr.test_all hv' hs y)

theorem PairTest.all_iff (ht : PairTest V F v) (hv : V.act v ≠ 0)
    (he : Ends (fun L => F L - interval A L)) (hh : Aᴴ = A) (hz : ntr A = 0) :
    (∀ y, PairTest V F y) ↔ ∀ᶠ L in atTop, SpinInvariant V (F L) := by
  obtain ⟨w,⟨hi,hw⟩,_⟩ := ht.directions hv he hh hz
  constructor
  · intro h
    have hm (b : Fin N) : Commute (V.act w) (V.T b) := by
      have hb := (hw (Pi.single b 1)).mp (h _)
      simpa [Rep.act,Pi.single_apply,ite_smul] using hb
    have hzero := central_field_zero (act_mem V w) hm
    simpa only [hzero,sumSpin,loc_zero,Finset.sum_const_zero,sub_zero] using hi
  intro h y
  have hzero : w = 0 := unique_field hv hi (by
    simpa only [V.act_zero,sumSpin,loc_zero,Finset.sum_const_zero,sub_zero] using h)
  exact (hw y).mpr (by rw [hzero,V.act_zero]; exact Commute.zero_left _)

end Kpz.Yangian.Range
