import Kpz.YangianRange.FreeRestriction
import Kpz.ThermalState.MarkPairing

/-!
# The ordered spin under partial trace

Although the ordered spin has pairs at every distance, it is
consistent under restriction to an arbitrary subinterval. Each
extra pair disappears under the trace because its generators
are centered at both sites.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

omit [NeZero d] in
lemma trace_ordered_zero (V : Rep G (Fin d)) (q : One d) (L : ℕ) :
    ntr (ordered V q L) = 0 := by
  simp only [ordered_eq_sites,ntr_smul,ntr_sum,ad_trace,Finset.sum_const_zero,mul_zero]

lemma trace_spin_zero {q : One d} (h : ntr q = 0) (L : ℕ) :
    ntr (sumSpin q L) = 0 := by
  simp only [sumSpin,ntr_sum,ntr_loc,h,Finset.sum_const_zero]

lemma trace_front_cross (X P : Obs d n) {R : Obs d m} (hr : ntr R = 0) :
    ntr (front n m X * tensor P R) = 0 := by
  rw [tensor_eq,← mul_assoc,← front_mul,ntr_separate (prefix_before _) (pad_after _),
    ntr_pad le_rfl R,hr,mul_zero]

lemma trace_back_cross (X : Obs d m) {P : Obs d n} (hp : ntr P = 0) (R : Obs d m) :
    ntr (back n m X * tensor P R) = 0 := by
  rw [tensor_eq,← mul_assoc,(commute_parts P X).symm.eq,mul_assoc,← back_mul,
    ntr_separate (prefix_before _) (pad_after _),ntr_pad (by omega) P,hp,zero_mul]

lemma trace_front_ordered (V : Rep G (Fin d)) (q : One d) (m : ℕ) (X : Obs d n) :
    ntr (front n m X * ordered V q (n+m)) = ntr (X * ordered V q n) := by
  rw [split_ordered,Matrix.mul_add,Matrix.mul_add,ntr_add,ntr_add,← front_mul,
    ntr_pad (by omega),ntr_separate (prefix_before X) (pad_after _),ntr_pad le_rfl,
    trace_ordered_zero,mul_zero,add_zero,mul_smul_comm,ntr_smul,Finset.mul_sum,ntr_sum]
  simp only [trace_front_cross _ _ (trace_spin_zero (V.ntr_T _) _),
    Finset.sum_const_zero,mul_zero,add_zero]

lemma trace_back_ordered (V : Rep G (Fin d)) (q : One d) (n : ℕ) (X : Obs d m) :
    ntr (back n m X * ordered V q (n+m)) = ntr (X * ordered V q m) := by
  rw [split_ordered,Matrix.mul_add,Matrix.mul_add,ntr_add,ntr_add,← back_mul,ntr_pad le_rfl,
    ntr_mul_comm (back n m X) (front n m _),ntr_separate (prefix_before _) (pad_after X),
    ntr_pad (by omega),trace_ordered_zero,zero_mul,zero_add,mul_smul_comm,ntr_smul,
    Finset.mul_sum,ntr_sum]
  have h (a : Fin N) : ntr (adM (V.T a) q) = 0 := ntr_comm_zero _ _
  simp only [trace_back_cross _ (trace_spin_zero (h _) _) _,Finset.sum_const_zero,
    mul_zero,add_zero]

theorem Free.ordered (V : Rep G (Fin d)) (q : One d) : Free (Yangian.ordered V q) := by
  intro o n L h X
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  have he : padL d 0 (o+n+r) o n X = front (o+n) r (back o n X) := by
    rw [front,back,pad_nested (by omega) le_rfl,zero_add]
  rw [he,trace_front_ordered,trace_back_ordered]

end Kpz.Yangian.Range
