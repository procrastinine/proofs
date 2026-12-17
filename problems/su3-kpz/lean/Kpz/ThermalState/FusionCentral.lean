import Kpz.ThermalState.FusionContents

/-!
# Symmetry of the product of the Casimir increments

An adjacent exchange moves through the two affected factors with
opposite constant terms. Those constants cancel on their product.
-/

noncomputable section

open Equiv Finset
namespace Kpz.ThermalState.Fusion

variable {n : ℕ} {R : Type*} [Ring R]

def contentProduct (S : Perm (Fin n) →* R) (X : Fin n → R) :=
  ((List.finRange n).map (increment S X)).prod

namespace Couplings

variable {S : Perm (Fin n) →* R} {X : Fin n → R}
    (h : Couplings S X) {p q r : Fin n}

lemma swap_square (S : Perm (Fin n) →* R) (p q : Fin n) :
    S (swap p q) * S (swap p q) = 1 := by rw [← map_mul,swap_mul_self,map_one]

include h

lemma late_swap (hp : r < p) (hq : r < q) :
    Commute (S (swap p q)) (increment S X r) := by
  have ha : ∀ j, j < r ↔ swap p q j < r := by
    intro j
    rw [swap_apply_def]
    split_ifs <;> subst_vars <;> omega
  have he := reindex S _ ha r
  have h₁ := h.permute (swap p q) r
  rw [swap_apply_of_ne_of_ne hp.ne hq.ne] at he h₁
  exact Commute.add_right h₁ he

lemma adjacent_left (hp : p.val + 1 = q.val) :
    S (swap p q) * increment S X p = increment S X q * S (swap p q) - 1 := by
  have hq : p < q := by omega
  have ha : ∀ j, j < p ↔ swap p q j < p := by
    intro j
    rw [swap_apply_def]
    split_ifs <;> subst_vars <;> omega
  have hi : Iio q = insert p (Iio p) := by
    rw [Finset.insert_Iio]
    ext j
    rw [mem_Iio,mem_Iic]
    omega
  have he := reindex S _ ha p
  rw [swap_apply_left] at he
  rw [increment,increment,jucys,jucys,hi,sum_insert (by simp),
    mul_add,h.permute,swap_apply_left,he,add_mul,add_mul,swap_square]
  abel

lemma adjacent_right (hp : p.val + 1 = q.val) :
    S (swap p q) * increment S X q = increment S X p * S (swap p q) + 1 := by
  have e := congrArg (fun w => S (swap p q) * w * S (swap p q)) (h.adjacent_left hp)
  rw [← mul_assoc,swap_square,one_mul,mul_sub,← mul_assoc (S _) (increment _ _ q),
    sub_mul,mul_assoc,swap_square,mul_one,mul_one,swap_square] at e
  exact (eq_sub_iff_add_eq.mp e).symm

lemma adjacent_pair (hp : p.val + 1 = q.val) :
    Commute (S (swap p q)) (increment S X p * increment S X q) := by
  change _ * _ = _ * _
  rw [← mul_assoc,h.adjacent_left hp,sub_mul,one_mul,mul_assoc,h.adjacent_right hp,
    mul_add,mul_one,add_sub_cancel_right,← mul_assoc,(h.commuting (p:=p) (q:=q) (by omega)).eq]

theorem adjacent (hp : p.val + 1 = q.val) :
    Commute (S (swap p q)) (contentProduct S X) := by
  have hpq : p < q := by omega
  have h₁ := List.perm_cons_erase (List.mem_finRange p)
  have h₂ := List.perm_cons_erase ((List.mem_erase_of_ne hpq.ne').mpr (List.mem_finRange q))
  have h₃ := (h₁.trans (h₂.cons p)).map (increment S X)
  have h₄ := (List.pairwise_lt_finRange n).map (increment S X) (fun _ _ he => h.commuting he)
  rw [contentProduct,h₃.prod_eq' h₄,List.map_cons,List.map_cons,
    List.prod_cons,List.prod_cons,← mul_assoc]
  refine (h.adjacent_pair hp).mul_right (Commute.list_prod_right _ _ ?_)
  intro z hz
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  have hrq : r ≠ q := by
    rintro rfl
    exact ((List.nodup_finRange n).erase p).not_mem_erase hr
  have hrp : r ≠ p := by
    rintro rfl
    exact (List.nodup_finRange n).not_mem_erase ((List.mem_erase_of_ne hrq).mp hr)
  by_cases h₅ : p < r
  · exact h.early_swap h₅ (by omega)
  exact h.late_swap (by omega) (by omega)

theorem transposition {p q : Fin n} (hp : p < q) :
    Commute (S (swap p q)) (contentProduct S X) := by
  by_cases he : p.val+1 = q.val
  · exact h.adjacent he
  let r : Fin n := ⟨p.val+1,by omega⟩
  have hpr : p.val+1 = r.val := rfl
  have hrq : r < q := by omega
  have h₀ := h.adjacent hpr
  have h₁ := transposition hrq
  have h₂ := Equiv.swap_mul_swap_mul_swap hrq.ne' hp.ne'
  rw [Equiv.swap_comm q r, Equiv.swap_comm r p] at h₂
  rw [← h₂,map_mul,map_mul]
  exact (h₀.mul_left h₁).mul_left h₀
termination_by q.val - p.val
decreasing_by omega

theorem symmetric (p : Fin n) : Commute (jucys S p) (contentProduct S X) :=
  Commute.sum_left _ _ _ fun _ hq => h.transposition (mem_Iio.mp hq)

end Couplings
end Kpz.ThermalState.Fusion
