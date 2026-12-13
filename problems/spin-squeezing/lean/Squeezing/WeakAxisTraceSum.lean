module

public import Squeezing.WeakAxisTraceMultiplicity
public import Squeezing.WeakAxisTraceScalar

@[expose] public section

/-!
# Moving a single reversal along an oriented arc

The fixed endpoint identifies an ordered pair. Reindexing by the
traversed bond instead makes all the differences for that bond
orthogonal components of the same vector.
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} [NeZero N] {b : ℕ} {g a h : ℝ} {v w : Space N}

namespace Trace
open GraphSpin.Quench (single double double_iff single_z)
open HybridProduct


def offset (N : ℕ) [NeZero N] (l : ℕ) : Fin N := Fin.ofNat N (l+1)

def value (v : Space N) (i : Fin N) (l : ℕ) :=
  amplitude v i (i+offset N l)

def jump (v : Space N) (i : Fin N) (l : ℕ) :=
  amplitude (changeAt v (i+offset N l)) i (i+offset N l)

theorem offset_value (hN : b < N) {l : ℕ} (hl : l < b) :
    (offset N l).val = l+1 := by
  rw [offset,Fin.ofNat_eq_cast,Fin.val_natCast,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hl hN)]

theorem offset_ne (hN : b < N) (i : Fin N) {l : ℕ} (hl : l < b) : i ≠ i+offset N l := by
  intro he
  have hz : (0 : Fin N) = offset N l := add_left_cancel ((add_zero i).trans he)
  have hh := congrArg Fin.val hz
  rw [offset_value hN hl,Fin.val_zero] at hh
  omega

theorem offset_inj (hN : b < N) {l k : ℕ} (hl : l < b) (hk : k < b)
    (he : offset N l = offset N k) : l = k := by
  have hh := congrArg Fin.val he
  rw [offset_value hN hl,offset_value hN hk] at hh
  omega

theorem jump_eq (hN : b < N) (v : Space N) (i : Fin N) (l : ℕ) (hl : l+1 < b) :
    jump v i l = value v i l - value v i (l+1) := by
  have he : i+offset N (l+1) = i+offset N l + 1 := by
    rw [add_assoc]
    congr 1
    apply Fin.ext
    have h₁ : (1 : Fin N).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < N)
    rw [Fin.val_add,h₁,offset_value hN hl,offset_value hN (by omega : l < b),
      Nat.mod_eq_of_lt (show l + 1 + 1 < N by omega)]
  rw [jump,value,value,he]
  exact amplitude_diff _ _ _ (offset_ne hN i (l := l) (by omega))
    (he ▸ offset_ne hN i hl)

theorem values_bound (hN : b < N) (v : Space N) :
    ∑ i, ∑ l ∈ range b, ‖value v i l‖^2 ≤ 2*‖v‖^2 := by
  rw [←sum_product']
  let f := fun p : Fin N × ℕ => (p.1,p.1+offset N p.2)
  refine le_trans ?_ (pair_bound v)
  apply sum_le_sum_of_injOn f
  · rintro ⟨i,k⟩ hk ⟨j,l⟩ hl he
    obtain ⟨rfl,he⟩ := Prod.mk.inj he
    have h₁ := mem_range.mp (mem_product.mp hk).2
    have h₂ := mem_range.mp (mem_product.mp hl).2
    exact Prod.ext rfl (offset_inj hN h₁ h₂ (add_left_cancel he))
  · intro p hp
    obtain ⟨⟨i,k⟩,hk,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _,offset_ne hN i (mem_range.mp (mem_product.mp hk).2)⟩
  · exact fun _ _ => le_rfl
  · exact fun _ _ _ => sq_nonneg _

theorem jumps_bound (hN : b < N) (v : Space N) :
    ∑ i, ∑ l ∈ range b, ‖jump v i l‖^2 ≤ 4*expval (kinetic N) v := by
  have ht (l : ℕ) :
      ∑ i, ‖jump v i l‖^2 = ∑ j, ‖amplitude (changeAt v j) (j-offset N l) j‖^2 := by
    simpa only [Equiv.coe_addRight,add_sub_cancel_right,jump] using
      Equiv.sum_comp (Equiv.addRight (offset N l))
        (fun j => ‖amplitude (changeAt v j) (j-offset N l) j‖^2)
  rw [sum_comm,←change_norm]
  simp only [ht]
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  refine le_trans ?_ (fixed_bound (changeAt v j) j)
  apply sum_le_sum_of_injOn (fun l => j-offset N l) _ (subset_univ _)
  · exact fun _ _ => le_rfl
  · exact fun _ _ _ => sq_nonneg _
  intro l hl k hk he
  exact offset_inj hN (mem_range.mp hl) (mem_range.mp hk) (sub_right_injective he)

end Trace
end Squeezing.WeakAxis
