import Kpz.ThermalState.FusionCancellation
import Kpz.Yangian.CasimirShift
import Kpz.YangianEnergy.Sites
import Kpz.LaxFamily.PermLax

/-!
# The level-one operator of defining spins

When the two-spin Casimir is a shifted permutation, its local
commutator is the transposition contribution to the ordered pair.
-/

noncomputable section

open Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Yangian Kpz.ThermalVertex
open Kpz.Profile.Scatter Matrix Finset Equiv
open scoped Topology BigOperators Kronecker

namespace Kpz.ThermalState.Fusion

variable {n d a s b m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    {p q : Fin n}

open Kpz.CurrentBound Kpz.Yangian.Periodic

lemma two_slot_swap (hp : p ≠ q) (x y : Cfg d n) :
    pair hp (swapM : Two d) x y = if x ∘ swap p q = y then 1 else 0 := by
  have e (i j : Fin d) :
      (loc p (single i j 1) * loc q (single j i 1)) x y =
       if i = x p ∧ j = x q then (if x ∘ swap p q = y then 1 else 0) else 0 := by
    rw [loc_mul_apply]
    conv_lhs =>
      enter [2,i',2]
      rw [← Matrix.mul_one (loc q _),loc_mul_apply]
    simp only [Function.update_of_ne hp.symm,single_apply]
    by_cases h : i = x p
    · subst i
      by_cases k : j = x q
      · subst j
        simp [Matrix.one_apply]
        rw [sum_eq_single (x p)]
        · rw [replace_swap x (p:=p) (q:=q) (b:=x q) (fun _ => rfl)]
          simp
        · intro j _ hj
          simp [Ne.symm hj]
        · simp
      · simp [k]
    · simp [h]
  rw [← sum_single_kron_single]
  simp only [← mul_kronecker_mul,mul_one,one_mul,map_sum,pair_kron,Matrix.sum_apply,e]
  simp [ite_and]

lemma pair_permutation (α : Type) [Fintype α] [DecidableEq α] (d : ℕ) (hp : p ≠ q) :
    siteHom α (Cfg d n) (pair hp swapM) = slotPerm α d n (swap p q) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  have h := slotPerm_left (swap p q) (1 : PairM α (Cfg d n)) a b x y
  rw [mul_one] at h
  rw [h,siteHom_apply,kronecker_apply,two_slot_swap]
  by_cases he : a = b <;> simp [Matrix.one_apply,he]

variable {N : ℕ} {G : LieAlg N}

def spinSlot (α : Type) [Fintype α] [DecidableEq α] (F : Rep G (Fin d))
    (p : Fin n) (x : Fin N) : PairM α (Cfg d n) :=
  siteHom α (Cfg d n) (loc p (F.T x))

theorem defining_pairs (α : Type) [Fintype α] [DecidableEq α] (n : ℕ)
    {F : Rep G (Fin d)} (h : CasimirShift F F swapM) :
    PairAction G (slotPerm α d n) (spinSlot α F) := by
  intro p q hp x
  let φ := (siteHom α (Cfg d n)).comp (pair (d:=d) hp.ne')
  have hl (x) : φ (siteL F x) = spinSlot α F q x := by
    simp only [φ,AlgHom.comp_apply,siteL,pair_kron,loc_one,mul_one,spinSlot]
  have hr (x) : φ (siteR F x) = spinSlot α F p x := by
    simp only [φ,AlgHom.comp_apply,siteR,pair_kron,loc_one,one_mul,spinSlot]
  have hs : φ swapM = slotPerm α d n (swap p q) := by
    rw [swap_comm p q]
    exact pair_permutation α d hp.ne'
  have he := congrArg φ (h.orientation x)
  simp only [twist_map,map_smul,map_sub,map_mul,hl,hr,hs] at he
  have hw : slotPerm α d n (swap p q) * spinSlot α F q x =
      spinSlot α F p x * slotPerm α d n (swap p q) := by
    simp only [spinSlot,← thA_site,slot_equivariant,swap_apply_right]
  rw [he,hw,sub_mul]

end Kpz.ThermalState.Fusion
