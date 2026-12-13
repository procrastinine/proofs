module

public import Quench.Protocol.FiniteTube

/-!
# Inserting the earliest mark

The time before the first mark is the whole interval for the
empty word. An extra point is earlier than all existing marks
precisely when it lies in that open interval. The associated
change of variables has product measure exactly.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open MeasureTheory

variable {n : ℕ} {x : Angles n} {s : ℝ}

def firstTime : {m : ℕ} → Angles m → ℝ
  | 0, _ => 1
  | _+1, y => y 0

def nextTime (x : Angles n) (j : Fin n) :=
  if h : j.val+1 < n then x ⟨j.val+1,h⟩ else 1

def postGap (x : Angles n) (j : Fin n) := nextTime x j - x j

theorem firstTime_continuous (n : ℕ) : Continuous (@firstTime n) := by
  cases n with
  | zero => exact continuous_const
  | succ n => exact continuous_apply 0

theorem postGap_continuous (j : Fin n) : Continuous (fun y => postGap y j) := by
  unfold postGap nextTime
  split <;> fun_prop

theorem Ordered.firstTime_mem (ho : Ordered x) : firstTime x ∈ Ioc (0:ℝ) 1 := by
  cases n with
  | zero => exact ⟨zero_lt_one,le_rfl⟩
  | succ n => exact ⟨(ho.2 0).1,(ho.2 0).2.le⟩

theorem Ordered.firstTime_le (ho : Ordered x) (j : Fin n) : firstTime x ≤ x j := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n => exact ho.1.monotone (Fin.zero_le j)

theorem Ordered.postGap_pos (ho : Ordered x) (j : Fin n) : 0 < postGap x j := by
  rw [postGap,sub_pos]
  unfold nextTime
  split
  · exact ho.1 (show j.val < j.val+1 from Nat.lt_succ_self _)
  exact (ho.2 j).2

theorem ordered_cons : Ordered (Fin.cons s x) ↔ Ordered x ∧ s ∈ Ioo 0 (firstTime x) := by
  rw [Ordered,Fin.strictMono_cons]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    have hs : s ∈ Ioo (0:ℝ) 1 := by simpa using h₃ 0
    refine ⟨⟨h₂,fun j => by simpa using h₃ j.succ⟩,hs.1,?_⟩
    cases n with
    | zero => exact hs.2
    | succ n => exact h₁ 0
  rintro ⟨ho,h⟩
  refine ⟨⟨fun j => h.2.trans_le (ho.firstTime_le j),ho.1⟩,?_⟩
  intro j
  cases j using Fin.cases with
  | zero => simpa using (show s ∈ Ioo (0:ℝ) 1 from ⟨h.1,h.2.trans_le ho.firstTime_mem.2⟩)
  | succ j => simpa using ho.2 j

theorem postGap_cons_zero (s : ℝ) (x : Angles n) :
    postGap (Fin.cons s x) 0 = firstTime x - s := by
  cases n with
  | zero => simp [postGap,nextTime,firstTime]
  | succ n => simp [postGap,nextTime,firstTime]

theorem postGap_cons_succ (s : ℝ) (x : Angles n) (j : Fin n) :
    postGap (Fin.cons s x) j.succ = postGap x j := by
  simp only [postGap,nextTime,Fin.val_succ,Fin.cons_succ]
  split
  · rename_i hj
    rw [dite_eq_left (by omega)]
    rfl
  rw [dite_eq_right (by omega)]

theorem integral_cons {f : Angles (n+1) → ℂ} (hf : Integrable f) :
    (∫ y, f y) = ∫ x : Angles n, ∫ s : ℝ, f (Fin.cons s x) := by
  have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => volume (α := ℝ)) 0).symm
  have hi := (hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hf
  rw [volume_pi,← hm.integral_comp' f]
  have hh := integral_prod_symm _ hi
  apply hh.trans
  rw [volume_pi]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,
    Fin.zero_succAbove,Function.comp_def,Equiv.coe_fn_mk]
  rfl

end Quench.Protocol
end
