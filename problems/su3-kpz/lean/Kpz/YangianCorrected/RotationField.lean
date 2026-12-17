import Kpz.YangianCorrected.RotationSize

/-!
# Joint physical spin on an interval

The operator assigned to a shorter interval commutes with the
fields outside it. This extends its total spin conservation to all
larger intervals, even in the presence of active corrections.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected
open Axis

namespace Cartesian.Family

variable {ι α : Type} [Fintype α] [DecidableEq α]
variable {F : Family ι (Mat α)} {t : Finset ι} {m l k n L r p s : ℕ} {K : ℝ}

open Kpz.Yangian.Corrected.Symmetric
open Kpz.Yangian.Corrected.Symmetric.Rotation hiding Bounded
variable {b : ℝ} {z : ℂ}

def siteField (F : Family ι (Mat α)) (s i : ℕ) := jointQ s (F.S i)

def field (F : Family ι (Mat α)) (s l n : ℕ) :=
  ∑ i ∈ Ico l n, F.siteField s i

lemma field_eq (F : Family ι (Mat α)) (s l n : ℕ) :
    F.field s l n = jointQ s (Q F.S l n) := by
  funext i
  simp only [field,siteField,jointQ,Q,Finset.sum_apply,Function.comp_apply,map_sum]

lemma field_succ (F : Family ι (Mat α)) (s : ℕ) (hl : l ≤ n) :
    F.field s l (n+1) = F.field s l n + F.siteField s n := by
  rw [field,sum_Ico_succ_top hl]
  rfl

lemma field_empty (F : Family ι (Mat α)) (s l : ℕ) : F.field s l l = 0 := by
  simp [field]

lemma Windows.one_field (hw : F.Windows t L K) (hL : 1 ≤ L) (s j : ℕ) :
    ‖F.siteField s j‖ ≤ fieldCost L K :=
  (jointQ_norm ..).trans (hw.site_bound hL j)

lemma Windows.field_bound (hw : F.Windows t L K) (hL : 1 ≤ L) (s l n : ℕ) :
    ‖F.field s l n‖ ≤ (↑(n-l:ℕ):ℝ)*fieldCost L K := by
  refine (norm_sum_le ..).trans ((sum_le_sum (fun i _ => hw.one_field hL s i)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico]

attribute [local instance 100] LieRing.ofAssociativeRing

lemma away_field (F : Family ι (Mat α)) (t : Finset ι) {j : ℕ}
    (hj : j < m ∨ n ≤ j) (i : Fin 3) : F.Away t m n (F.S j i) where
  site y h₁ h₂ a := by
    rcases hj with h|h
    · have he := F.separate j y (by omega) i a
      rw [Ring.lie_def,sub_eq_zero] at he
      exact he
    · have he := F.separate y j (by omega) a i
      rw [Ring.lie_def,sub_eq_zero] at he
      exact he.symm
  term u hu a := by
    have hi := (mem_filter.mp hu).2
    have he := F.local_site u j (by omega) a i
    rw [Ring.lie_def,sub_eq_zero] at he
    exact he.symm

variable {U : (PairM (SymIdx 2 s) α)ˣ}

lemma field_fixed (F : Family ι (Mat α))
    (h : ∀ j, l ≤ j → j < n → act U (F.siteField s j) = F.siteField s j) :
    act U (F.field s l n) = F.field s l n := by
  rw [field,map_sum]
  exact sum_congr rfl (fun i hi => h i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)

lemma extend_spin (F : Family ι (Mat α))
    (hc : Conserves U (jointAux α s) (F.field s m k))
    (hf : ∀ j, j < m ∨ k ≤ j → act U (F.siteField s j) = F.siteField s j)
    (hl : l ≤ m) (hm : m ≤ k) (hk : k ≤ n) :
    Conserves U (jointAux α s) (F.field s l n) := by
  have h₁ := F.field_fixed (U:=U) (l:=l) (n:=m) (fun j _ hj => hf j (.inl hj))
  have h₂ := F.field_fixed (U:=U) (l:=k) (n:=n) (fun j hj _ => hf j (.inr hj))
  have he : F.field s l n = F.field s m k + F.field s l m + F.field s k n := by
    rw [field,field,field,field,add_comm (∑ j ∈ Ico m k, _),
      sum_Ico_consecutive _ hl hm,sum_Ico_consecutive _ (hl.trans hm) hk]
  rw [Conserves,he,← add_assoc,← add_assoc,map_add,map_add,h₁,h₂]
  exact congrArg (fun Z => Z + F.field s l m + F.field s k n) hc

end Cartesian.Family
end Kpz.Yangian.Corrected

