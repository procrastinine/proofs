import Kpz.YangianRange.CrossingPatch

/-!
# The one-spin pairing of a local variation

A commutator with an invariant physical observable is orthogonal
to every total spin, with the auxiliary matrix left free. For a
translated insertion this pairing detects precisely the commutator
of its physical mean with the first spin moment of the gate.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalTransport.Auxiliary Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Crossing

open Periodic Block Row

variable {N d m n L o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

def couple (q : One d) (R : Two d) := trR (siteHom (Fin d) _ q * R)

def spinProbe (q : One d) : register d m →ₗ[ℂ] One d where
  toFun X := trR (phys (sumSpin q m) * X)
  map_add' _ _ := by rw [Matrix.mul_add,trR_add]
  map_smul' _ _ := by rw [mul_smul_comm,trR_smul,RingHom.id_apply]

omit [NeZero d] in
lemma probe_apply (q : One d) (X : register d m) :
    spinProbe q X = trR (phys (sumSpin q m) * X) := rfl

omit [NeZero d] in
lemma probe_commutes {q : One d} {B : Obs d m} (hb : Commute B (sumSpin q m))
    (M : register d m) : spinProbe q (adM (phys B) M) = 0 := by
  rw [probe_apply,ad_apply,Matrix.mul_sub,trR_sub,← mul_assoc,
    (hb.map (siteHom (Fin d) _)).symm.eq,mul_assoc,phys_cycle,← mul_assoc,sub_self]

lemma probe_left (q : One d) (R : Two d) (X : register d m) :
    spinProbe q (pad (m+1) 1 X * thA 0 R) =
      spinProbe q X * trR R + trR X * couple q R := by
  rw [probe_apply,spin_head,phys,map_add,Matrix.add_mul,trR_add,← mul_assoc,
    suffixPad,← pad_site,← pad_mul _ _ (by omega),trace_left,phys_cycle _ (loc 0 q),
    mul_assoc,← thA_site,← map_mul,trace_left,← phys_cycle R]
  rfl

lemma probe_right (q : One d) (R : Two d) (X : register d m) :
    spinProbe q (thA (Fin.last m) R * pad (m+1) 0 X) =
      trR R * spinProbe q X + couple q R * trR X := by
  rw [probe_apply,spin_last,phys,map_add,Matrix.add_mul,trR_add,
    phys_cycle,mul_assoc,prefixPad,← pad_site,← pad_mul _ _ (by omega),
    trace_right,← phys_cycle X,← mul_assoc,← thA_site,← map_mul,trace_right]
  rfl

omit [NeZero d] in
lemma Conserves.mean {R : Two d} (hr : Conserves V R) : ∃ c : ℂ, trR R = c • 1 := by
  apply V.irred
  intro a
  have h := congrArg trR (hr a).eq
  rw [total_apply,Matrix.mul_add,Matrix.add_mul,trR_add,trR_add,
    trR_one_kron_comm,trR_mul_kron,trR_kron_mul] at h
  exact add_right_cancel h

lemma spin_cut {q : One d} {R : Two d} (hr : Conserves V R) (X : register d m) :
    spinProbe q (cut R X) = adM (trR X) (couple q R) := by
  obtain ⟨c,hc⟩ := hr.mean
  rw [cut_apply,map_sub,probe_left,probe_right,hc,mul_smul_comm,
    smul_mul_assoc,Matrix.one_mul,Matrix.mul_one,add_sub_add_left_eq_sub,ad_apply]

omit [NeZero d] in
lemma tr_commutes (B : Obs d m) (M : register d m) :
    trR (adM (phys B) M) = 0 := by
  rw [ad_apply,trR_sub,phys_cycle,sub_self]

lemma cut_mean {R : Two d} (hr : Conserves V R) (X : register d m) :
    trR (cut R X) = 0 := by
  obtain ⟨c,hc⟩ := hr.mean
  rw [trace_cut,hc,map_smul,ad_apply,Matrix.mul_one,Matrix.one_mul,sub_self,smul_zero]

end Kpz.Yangian.Range.Crossing
