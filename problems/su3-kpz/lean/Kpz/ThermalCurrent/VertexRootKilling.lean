import Kpz.Yangian.RootCoordinates

/-!
# Bounds for the Killing form of the grade zero roots

The full Killing form is scalar. Its contraction against the
grading weight fixes the first moment of the grade one roots.
Their pairing with a selected long root is a nonnegative integer,
and the root itself contributes an extra two to the second moment.
-/

noncomputable section

open Finset Kpz.Yangian

namespace Kpz.ThermalCurrent

variable {I J H L : Type} [Fintype J] [Fintype H] [Fintype L]

def leviKilling (δ : J → L → ℝ) (u v : L → ℝ) : ℝ :=
  2 * ∑ j, (δ j ⬝ᵥ u) * (δ j ⬝ᵥ v)

theorem leviKilling_bound [DecidableEq I] (Γ : LongRoots I L)
    (δ : J → L → ℝ) (β : H → L → ℝ) (ω : L → ℝ) (a : ℝ)
    (hg : ∀ i, Γ.γ i ⬝ᵥ ω = 1)
    (hd : ∀ j, δ j ⬝ᵥ ω = 0)
    (hb : ∀ j, β j ⬝ᵥ ω = 1)
    (hn : ∀ i j, ∃ n : ℕ, Γ.γ i ⬝ᵥ β j = n)
    (hm : ∀ i, ∃ j, β j = Γ.γ i)
    (hk : ∀ u v, a*(u ⬝ᵥ v) = leviKilling δ u v +
      2*∑ j, (β j ⬝ᵥ u) * (β j ⬝ᵥ v))
    (i j : I) :
    leviKilling δ (Γ.γ i) (Γ.γ j) ≤ if i=j then a-4 else 0 := by
  have hp (i : I) (k : H) : 0 ≤ β k ⬝ᵥ Γ.γ i ∧
      β k ⬝ᵥ Γ.γ i ≤ (β k ⬝ᵥ Γ.γ i)*(β k ⬝ᵥ Γ.γ i) := by
    obtain ⟨n,he⟩ := hn i k
    rw [dotProduct_comm,he]
    exact ⟨Nat.cast_nonneg _,by
      cases n with
      | zero => norm_num
      | succ n => push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) n]⟩
  have he := hk (Γ.γ i) (Γ.γ j)
  split_ifs with hij
  · subst j
    rw [Γ.norm] at he
    have ht := hk (Γ.γ i) ω
    simp only [hg,mul_one,leviKilling,hd,mul_zero,Finset.sum_const_zero,zero_add,hb] at ht
    obtain ⟨k,hk'⟩ := hm i
    have hl := single_le_sum
      (f:=fun r => (β r ⬝ᵥ Γ.γ i)*(β r ⬝ᵥ Γ.γ i) - β r ⬝ᵥ Γ.γ i)
      (fun r _ => sub_nonneg.mpr (hp i r).2) (mem_univ k)
    rw [hk',Γ.norm,sum_sub_distrib] at hl
    linarith only [he,ht,hl]
  rw [Γ.orth i j hij,mul_zero] at he
  have hq : 0 ≤ ∑ k, (β k ⬝ᵥ Γ.γ i)*(β k ⬝ᵥ Γ.γ j) :=
    sum_nonneg fun k _ => mul_nonneg (hp i k).1 (hp j k).1
  linarith only [he,hq]

end Kpz.ThermalCurrent
