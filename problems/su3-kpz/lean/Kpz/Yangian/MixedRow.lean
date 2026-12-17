import Kpz.Yangian.MixedSlope

/-!
# Quadratic rows and their first coefficients

The argument uses the spin symmetry and the scalar commutant of the
full row. The spin on the auxiliary space may be reducible. The only
local rigidity needed is an infinitesimal condition on a constant
term compatible with unitarity and spin symmetry.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian.Mixed

variable {α β γ : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  {I J : Type}

open Kpz.Profile.Cut

variable {N : ℕ} {G : LieAlg N} {V : Rep G γ}

def leading (V : Rep G γ) (T : Fin N → Mat α) (c : ℂ) : PairM α γ :=
  c • 1 + Complex.I • ∑ a, auxHom α γ (T a) * siteHom α γ (V.T a)

structure Row (V : Rep G γ) (α : Type) [Fintype α] [DecidableEq α] where
  L : ℝ → PairM α γ
  T : Fin N → Mat α
  herm : ∀ a, (T a)ᴴ = T a
  c : ℂ
  expansion : ∀ x : ℝ, L x = L 0 + (x:ℂ) • leading V T c + (x:ℂ)^2 • 1
  symmetry : ∀ x a, Commute (L x) (pair (T a) (V.T a))
  unit : ∀ x, ∃ r : ℂ, (L x)ᴴ * L x = r • 1 ∧ L x * (L x)ᴴ = r • 1
  simple : ScalarComm (entries L)

namespace Row

variable (A : Row V α) (B : Row V β)

def Rigid : Prop :=
  ∀ Z : PairM α γ, (∀ a, Commute Z (pair (A.T a) (V.T a))) →
    (∀ x, (A.L x)ᴴ * Z = Z * A.L x) →
    ∃ X : Mat α, (∀ a, Commute X (A.T a)) ∧ ∀ x, Z = adM (auxHom α γ X) (A.L x)

abbrev T₂ (a : Fin N) := pair (A.T a) (B.T a)
abbrev total (a : Fin N) := pair (A.T₂ B a) (V.T a)
abbrev first (x : ℝ) := left α β γ (A.L x)
abbrev second (x : ℝ) := right α β γ (B.L x)
abbrev lin := leading V A.T A.c
abbrev linA := left α β γ A.lin
abbrev linB := right α β γ B.lin

lemma monic : Monic A.L := ⟨A.lin,A.expansion⟩

lemma first_expansion (x : ℝ) :
    A.first (β:=β) x = A.first 0 + (x:ℂ) • A.linA + (x:ℂ)^2 • 1 := by
  unfold first
  rw [A.expansion x,map_add,map_add,map_smul,map_smul,map_one]

lemma second_expansion (x : ℝ) :
    B.second (α:=α) x = B.second 0 + (x:ℂ) • B.linB + (x:ℂ)^2 • 1 := by
  unfold second
  rw [B.expansion x,map_add,map_add,map_smul,map_smul,map_one]

lemma T₂_herm (a : Fin N) : (A.T₂ B a)ᴴ = A.T₂ B a := by
  rw [T₂,pair,conjTranspose_add,conjTranspose_auxHom,conjTranspose_siteHom,A.herm,B.herm]

lemma total_herm (a : Fin N) : (A.total B a)ᴴ = A.total B a := by
  rw [total,pair,conjTranspose_add,conjTranspose_auxHom,conjTranspose_siteHom,A.T₂_herm,V.herm]

lemma joint_lin : A.linA + B.linB = leading V (A.T₂ B) (A.c+B.c) := by
  simp only [leading,linA,linB,lin,left,right,map_add,map_smul,map_one,map_sum,map_mul,
    extend_auxHom,extend_siteHom,T₂,pair,add_mul,Finset.sum_add_distrib,add_smul,smul_add]
  abel

lemma balance {X : PairM α β} (h : ∀ a, Commute X (A.T₂ B a)) :
    Commute (firstTwo α β γ X) (A.linA + B.linB) := by
  rw [joint_lin,leading]
  refine ((Commute.one_right _).smul_right _).add_right (Commute.smul_right ?_ _)
  rw [Commute,SemiconjBy,Finset.mul_sum,Finset.sum_mul]
  exact sum_congr rfl fun a _ => ((Commute.map (h a) (auxHom _ γ)).mul_right
    (comm_pair X (V.T a))).eq

lemma slope {X : PairM α β} (h : ∀ a, Commute X (A.T₂ B a)) :
    adM (firstTwo α β γ X) (A.first 1) - adM (firstTwo α β γ X) (A.first 0) +
    (adM (firstTwo α β γ X) (B.second 1) - adM (firstTwo α β γ X) (B.second 0)) = 0 := by
  rw [A.first_expansion 1,B.second_expansion 1]
  have he := ad_eq_zero (A.balance B h).eq
  rw [map_add] at he
  simp only [map_add,map_smul,Complex.ofReal_one,one_smul,ad_apply _ 1,one_mul,mul_one,
    sub_self,smul_zero,add_zero,add_sub_cancel_left]
  exact he

end Row
end Kpz.Yangian.Mixed
