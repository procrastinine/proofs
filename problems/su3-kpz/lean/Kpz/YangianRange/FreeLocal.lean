import Kpz.YangianRange.FreeTerms
import Kpz.YangianRange.FieldCriterion
import Kpz.YangianRange.Centered

/-!
# An explicit test on one interaction interval

The one-site restriction determines the only possible uniform
field. Subtract its projection on the Lie generators at the first
site of the canonical density. To test one direction, one now
checks commutation of that field with the spin, invariance of the
remaining density and a single linear difference equation.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {A B : Obs d (m+1)} {F : ∀ L, Obs d L} {v w : Fin N → ℝ}

lemma Canonical.same (ha : Canonical A) (hb : Canonical B)
    (he : Ends (fun L => F L - interval A L))
    (he' : Ends (fun L => F L - interval B L)) : A = B := by
  have h : Ends (interval (A-B)) := by
    apply (he'.sub he).congr
    exact Eventually.of_forall fun L => by rw [interval_sub]; abel
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨_,hp,hl⟩ := linear_growth (ha.sub hb) (Y:=interval (A-B))
    (Ends.zero.congr (Eventually.of_forall fun _ => (sub_self _).symm)) hn
  exact hp.not_ge (h.small.not_linear hl)

def oneField (V : Rep G (Fin d)) (F : ∀ L, Obs d L) (a : Fin N) : ℝ :=
  (ntr (loc 0 (V.T a) * F 1)).re / V.cT

namespace FreeInteraction

variable (ha : FreeInteraction A F)
include ha

lemma first_site (hi : ∀ᶠ L in atTop, SpinInvariant V (F L - sumSpin (V.act w) L)) :
    F 1 = loc 0 (V.act w) := by
  have hf := ha.free.sub (Free.field (V.ntr_act w))
  have h := scalar_one (hf.invariant_all hi 1)
  rw [sumSpin,Fin.sum_univ_one,ntr_sub,ha.one,ntr_loc,V.ntr_act,sub_zero,zero_smul] at h
  exact sub_eq_zero.mp h

lemma oneField_eq (hv : V.act v ≠ 0)
    (hi : ∀ᶠ L in atTop, SpinInvariant V (F L - sumSpin (V.act w) L)) :
    oneField V F = w := by
  funext b
  rw [oneField,ha.first_site hi,loc_mul_loc,ntr_loc,V.ntr_T_mul_act,
    ← Complex.ofReal_mul,Complex.ofReal_re,mul_div_cancel_right₀ _ (Crossing.metric_ne hv)]

theorem split (hv : V.act v ≠ 0) (ht : PairTest V F v) :
    Commute (V.act (oneField V F)) (V.act v) ∧
    Represents V (A - loc 0 (V.act (oneField V F)))
      (fun L => F L - sumSpin (V.act (oneField V F)) L) ∧
    PairTest V (fun L => F L - sumSpin (V.act (oneField V F)) L) v := by
  obtain ⟨w,B,hm,_,_,hc,hr,hs⟩ := ht.remove_field hv ha.ends ha.herm ha.canonical.trace
  have he := (ha.canonical.sub (Canonical.loc_zero (V.ntr_act w) m)).same hc
    (ha.ends.sub_field _) hr.ends
  rw [ha.oneField_eq hv hr.invariant,he]
  exact ⟨hm,hr,hs⟩

theorem local_test (hv : V.act v ≠ 0) :
    PairTest V F v ↔
      Commute (V.act (oneField V F)) (V.act v) ∧
      SpinInvariant V (A - loc 0 (V.act (oneField V F))) ∧
      Difference (adM (A - loc 0 (V.act (oneField V F))) (ordered V (V.act v) (m+1))) := by
  constructor
  · intro ht
    obtain ⟨hm,hr,hs⟩ := ha.split hv ht
    exact ⟨hm,hr.spin,(hr.test_local v).mp hs⟩
  rintro ⟨hm,hi,hd⟩
  have hf := ha.free.sub (Free.field (V.ntr_act (oneField V F)))
  have he := ha.ends.sub_field (V.act (oneField V F))
  have hr : Represents V (A - loc 0 (V.act (oneField V F)))
      (fun L => F L - sumSpin (V.act (oneField V F)) L) :=
    ⟨hi,Eventually.of_forall (hf.invariant he (Eventually.of_forall (interval_invariant hi))),he⟩
  exact (pair_sub_field hm).mp ((hr.test_local v).mpr hd)

theorem directions (hv : V.act v ≠ 0) (ht : PairTest V F v) (y : Fin N → ℝ) :
    PairTest V F y ↔ Commute (V.act (oneField V F)) (V.act y) := by
  obtain ⟨_,⟨hi,h⟩,_⟩ := ht.directions hv ha.ends ha.herm ha.canonical.trace
  rw [ha.oneField_eq hv hi]
  exact h y

end FreeInteraction
end Kpz.Yangian.Range
