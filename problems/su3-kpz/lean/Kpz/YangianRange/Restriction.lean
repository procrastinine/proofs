import Kpz.YangianRange.FreeLocal
import Kpz.YangianRange.TraceFree

/-!
# Canonical free restriction of a density

At each width we retain the part acting on both endpoints and
pass the two partial traces to a shorter interval. Iterating
removes precisely the scalar energy and gives a free restriction
that agrees with the centered translation sum up to fixed end
terms. These properties characterize the result on all intervals.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {A B : Obs d (m+1)} {F H : ∀ L, Obs d L}

lemma Free.trace (hf : Free F) (n : ℕ) : ntr (F n) = ntr (F 0) := by
  have h := hf (show 0+0 ≤ n by omega) 1
  rwa [Kpz.Experiment.pad_identity (by omega),one_mul,one_mul] at h

lemma Free.eq_zero (hf : Free F) (hz : ntr (F 1) = 0) (he : Ends F) : F = 0 := by
  funext n
  exact hf.centered_ends (fun j => by rw [hf.trace j,← hf.trace 1,hz]) he n

lemma Free.equal (hf : Free F) (hg : Free H) (hz : ntr (F 1) = ntr (H 1))
    (he : Ends (fun L => F L - H L)) : F = H := by
  apply sub_eq_zero.mp
  exact (hf.sub hg).eq_zero (by rw [ntr_sub,hz,sub_self]) he

lemma Free.add (hf : Free F) (hg : Free H) : Free (fun L => F L + H L) := by
  intro o n L h X
  rw [Matrix.mul_add,ntr_add,hf h,hg h,Matrix.mul_add,ntr_add]

lemma Free.smul (hf : Free F) (z : ℂ) : Free (fun L => z • F L) := by
  intro o n L h X
  rw [mul_smul_comm,ntr_smul,hf h,mul_smul_comm,ntr_smul]

def restriction : {m : ℕ} → Obs d (m+1) → ∀ L, Obs d L
  | 0, A, L => interval (topPart A) L
  | _+1, A, L => interval (topPart A) L + restriction (shorter A) L

namespace restriction

lemma free (A : Obs d (m+1)) : Free (restriction A) := by
  induction m with
  | zero =>
    intro o n L h X
    rw [restriction,restriction]
    exact (topPart_full A).free h X
  | succ m ih =>
    intro o n L h X
    rw [restriction,restriction]
    exact ((topPart_full A).free.add (ih (shorter A))) h X

lemma trace (A : Obs d (m+1)) (L : ℕ) : ntr (restriction A L) = 0 := by
  rw [(free A).trace]
  induction m with
  | zero => simp [restriction,interval,ntr_zero]
  | succ m ih => simp [restriction,interval,ih]

lemma invariant (hi : SpinInvariant V A) (L : ℕ) : SpinInvariant V (restriction A L) := by
  induction m with
  | zero => rw [restriction]; exact interval_invariant (spin_top hi) _
  | succ m ih =>
    rw [restriction]
    exact fun b => (interval_invariant (spin_top hi) L b).add_left (ih (spin_shorter hi) b)

lemma herm (hh : Aᴴ = A) (L : ℕ) : (restriction A L)ᴴ = restriction A L := by
  have h {k : ℕ} {Y : Obs d (k+1)} (hy : Yᴴ = Y) :
      (interval (topPart Y) L)ᴴ = interval (topPart Y) L := by
    rw [interval,conjTranspose_sum]
    exact sum_congr rfl fun _ _ => by rw [← Kpz.Experiment.pad_adjoint,topPart_herm hy]
  induction m with
  | zero => rw [restriction,h hh]
  | succ m ih => rw [restriction,conjTranspose_add,h hh,ih (shorter_herm hh)]

lemma ends (hz : ntr A = 0) : Ends (fun L => interval A L - restriction A L) := by
  induction m with
  | zero =>
    have hl : (siteMU (0:Fin 1)).ptr A = 0 := by
      rw [ptr_left,empty_eq_zero (X:=dropLeft A) (by rw [dropLeft_trace,hz]),map_zero]
    have hh : Full A := ⟨hl,hl⟩
    exact Ends.zero.congr (Eventually.of_forall fun L => by rw [restriction,hh.fix,sub_self])
  | succ m ih =>
    have ht : ntr (shorter A) = 0 := (shorter_trace A).trans hz
    apply ((shorter_ends A).add (ih ht)).congr
    exact Eventually.of_forall fun L => by rw [restriction]; abel

lemma scalar (A : Obs d (m+1)) : restriction (traceFree A) = restriction A := by
  funext L
  induction m with
  | zero => rw [restriction,restriction,traceFree_top]
  | succ m ih =>
    have he : shorter (traceFree A) = traceFree (shorter A) := by
      have e : dropLeft (traceFree A) = dropLeft A - ntr A • 1 := by
        apply pad_injective (d:=d) (o:=1) (L:=m+2) (by omega)
        rw [map_sub,map_smul,Kpz.Experiment.pad_identity (by omega),← ptr_left,← ptr_left,
          traceFree,MU.ptr_sub,MU.ptr_smul,MU.ptr_of_comm _ (MU.comm_one _)]
      have eo : occupied 0 (traceFree A) = occupied 0 A := by
        rw [traceFree,map_sub,map_smul,occupied_apply _ 1,MU.ptr_of_comm _ (MU.comm_one _),
          sub_self,smul_zero,sub_zero]
      conv_rhs => rw [traceFree,shorter_trace]
      rw [shorter,shorter,e,eo]
      abel
    rw [restriction,restriction,traceFree_top,he,ih]

theorem agrees (A : Obs d (m+1)) :
    Ends (fun L => restriction A L - interval (traceFree A) L) := by
  apply (Ends.zero.sub (ends (traceFree_trace A))).congr
  exact Eventually.of_forall fun L => by rw [scalar]; abel

theorem unique (hf : Free F) (hz : ntr (F 1) = 0)
    (he : Ends (fun L => F L - interval (traceFree A) L)) :
    F = restriction A := by
  refine hf.equal (free A) (by rw [hz,trace]) ?_
  exact (he.sub (agrees A)).congr (Eventually.of_forall fun L => by abel)

theorem interaction (hh : Aᴴ = A) :
    ∃ B : Obs d (m+1), FreeInteraction B (restriction A) := by
  obtain ⟨B,hb,_,hc,he⟩ := (agrees A).canonical (traceFree_herm hh) (traceFree_trace _)
  exact ⟨B,free A,trace A 1,hc,hb,he⟩

end restriction
end Kpz.Yangian.Range
