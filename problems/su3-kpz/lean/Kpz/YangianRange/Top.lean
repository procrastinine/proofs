import Kpz.YangianRange.FiniteSum
import Kpz.ThermalCurrent.VertexTraceRotate

/-!
# Removing the two endpoint traces

The part of a density which uses both endpoints has zero partial
trace at each of them. What remains, after summing all translates,
has a density of smaller width and two fixed end terms.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

def occupied (i : Fin L) : Module.End ℂ (Obs d L) :=
  LinearMap.id - (siteMU i).ptrL

def endsPart (i j : Fin L) : Module.End ℂ (Obs d L) :=
  (occupied j).comp (occupied i)

abbrev topPart (X : Obs d (m+1)) := endsPart 0 (Fin.last m) X

structure Full (X : Obs d (m+1)) : Prop where
  left : (siteMU (0 : Fin (m+1))).ptr X = 0
  right : (siteMU (Fin.last m)).ptr X = 0

variable {X Y : Obs d L} {A : Obs d (m+1)} {i j : Fin L}

omit [NeZero d] in
lemma occupied_apply (i : Fin L) (X : Obs d L) : occupied i X = X - (siteMU i).ptr X := rfl

omit [NeZero d] in
lemma endsPart_apply (i j : Fin L) (X : Obs d L) :
    endsPart i j X = occupied j (occupied i X) := rfl

omit [NeZero d] in
lemma endsPart_swap (h : i ≠ j) (X : Obs d L) : endsPart i j X = endsPart j i X := by
  simp only [endsPart_apply,occupied_apply,MU.ptr_sub,
    (siteMU i).ptr_comm_ptr (siteMU j) (siteMU_commutes h)]
  abel

lemma endsPart_left (h : (siteMU i).Comm X) (j : Fin L) : endsPart i j X = 0 := by
  rw [endsPart_apply,occupied_apply i,MU.ptr_of_comm _ h,sub_self,map_zero]

lemma endsPart_right (h : (siteMU j).Comm X) (i : Fin L) : endsPart i j X = 0 := by
  by_cases hi : i = j
  · subst i; exact endsPart_left h j
  rw [endsPart_swap hi,endsPart_left h]

omit [NeZero d] in
lemma endsPart_fix (hl : (siteMU i).ptr X = 0) (hr : (siteMU j).ptr X = 0) :
    endsPart i j X = X := by
  rw [endsPart_apply,occupied_apply i,hl,sub_zero,occupied_apply j,hr,sub_zero]

lemma occupied_zero (i : Fin L) (X : Obs d L) : (siteMU i).ptr (occupied i X) = 0 := by
  rw [occupied_apply,MU.ptr_sub,MU.ptr_ptr,sub_self]

lemma topPart_full (A : Obs d (m+1)) : Full (topPart A) := by
  have hr : (siteMU (Fin.last m)).ptr (topPart A) = 0 := by
    rw [topPart,endsPart_apply,occupied_zero]
  refine ⟨?_,hr⟩
  by_cases h : (0 : Fin (m+1)) = Fin.last m
  · rw [h]; exact hr
  rw [topPart,endsPart_swap h,endsPart_apply,occupied_zero]

lemma Full.trace (h : Full A) : ntr A = 0 := by
  rw [← ntr_ptr (X:=A) 0,h.left,ntr_zero]

omit [NeZero d] in
lemma Full.fix (h : Full A) : topPart A = A := by
  rw [topPart,endsPart_apply,occupied_apply 0,h.left,sub_zero,occupied_apply,h.right,sub_zero]

lemma spin_ptr (h : SpinInvariant V X) (i : Fin L) :
    SpinInvariant V ((siteMU i).ptr X) := by
  intro a
  apply Commute.symm
  rw [commute_iff_eq,← sub_eq_zero,← ad_apply,Kpz.ThermalCurrent.Sparse.trace_generator,
    ad_eq_zero (h a).symm.eq,MU.ptr_zero]

lemma spin_occupied (h : SpinInvariant V X) (i : Fin L) : SpinInvariant V (occupied i X) :=
  fun a => (h a).sub_left (spin_ptr h i a)

lemma spin_top (h : SpinInvariant V A) : SpinInvariant V (topPart A) :=
  spin_occupied (spin_occupied h 0) (Fin.last m)

lemma spin_of_pad (h : o + m ≤ L) {A : Obs d m}
    (ha : SpinInvariant V (padL d 0 L o m A)) : SpinInvariant V A := by
  intro a
  apply Commute.symm
  have he := ad_eq_zero (ha a).symm.eq
  rw [sumSpin_ad h,← map_zero (padL d 0 L o m)] at he
  exact sub_eq_zero.mp (pad_injective h he)

lemma spin_dropLeft (h : SpinInvariant V A) : SpinInvariant V (dropLeft A) := by
  have hh := spin_ptr h 0
  rw [ptr_left] at hh
  exact spin_of_pad (by omega) hh

lemma spin_dropRight (h : SpinInvariant V A) : SpinInvariant V (dropRight A) := by
  have hh := spin_ptr h (Fin.last _)
  rw [ptr_right] at hh
  exact spin_of_pad (by omega) hh

/-- The part strictly below the highest width, in a common shorter window. -/
def shorter (A : Obs d (m+1)) := dropLeft A + dropRight (occupied 0 A)

lemma shorter_trace (A : Obs d (m+1)) : ntr (shorter A) = ntr A := by
  rw [shorter,ntr_add,dropLeft_trace,dropRight_trace,occupied_apply,ntr_sub,ntr_ptr,
    sub_self,add_zero]

lemma spin_shorter (h : SpinInvariant V A) : SpinInvariant V (shorter A) :=
  fun a => (spin_dropLeft h a).add_left (spin_dropRight (spin_occupied h 0) a)

lemma topPart_equation (A : Obs d (m+1)) :
    A = topPart A + suffixPad (dropLeft A) + prefixPad (dropRight (occupied 0 A)) := by
  rw [topPart,endsPart_apply,occupied_apply (Fin.last m),ptr_right,occupied_apply,ptr_left,
    suffixPad,prefixPad]
  abel

lemma shorter_ends (A : Obs d (m+2)) :
    Ends (fun L => interval A L - interval (topPart A) L - interval (shorter A) L) := by
  refine ⟨m+1,-dropLeft A,-dropRight (occupied 0 A),?_⟩
  filter_upwards [eventually_ge_atTop (m+1)] with L hl
  conv_lhs => lhs; lhs; arg 1; rw [topPart_equation A]
  rw [interval_add,interval_add,shorter,interval_add,suffix_interval _ hl,
    prefix_interval (dropRight _) hl,map_neg,map_neg]
  abel

theorem Represents.descend {A : Obs d (m+2)} {F : ∀ L, Obs d L}
    (ha : Represents V A F) (h : topPart A = 0) : Represents V (shorter A) F := by
  refine ⟨spin_shorter ha.spin,ha.invariant,?_⟩
  apply (ha.ends.add (shorter_ends A)).congr
  exact Eventually.of_forall fun L => by rw [h,interval_zero]; abel

end Kpz.Yangian.Range
