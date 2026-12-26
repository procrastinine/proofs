import Kpz.YangianCorrected.SignWindow
import Kpz.YangianCorrected.RotorVector

/-!
# Cuts with the extra register

The three powers of the flip in the join cancel because the parity
of a pair is the sum of the two parities. Conjugating a physical
operator also cancels the extra flip.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Profile.Scatter (hs_smul hs_mul_left hs_mul_right hs_adjoint hs_sub)
open scoped Matrix.Norms.L2Operator Kronecker IsMulCommutative
namespace Kpz.Yangian.Corrected
open Fundamental Strings
attribute [local instance 100] LieRing.ofAssociativeRing

theorem blocks_ext {α ω : Type} [Fintype α] [DecidableEq α] [Fintype ω] [DecidableEq ω]
    {U V : PairM α ω} (h : ∀ i j, blocks U i j = blocks V i j) : U = V := by
  ext ⟨a,i⟩ ⟨b,j⟩
  exact congrFun (congrFun (h i j) a) b

theorem blocks_star {α ω : Type} [Fintype α] [DecidableEq α] [Fintype ω] [DecidableEq ω]
    (U : PairM α ω) (i j : ω) : blocks Uᴴ i j = (blocks U j i)ᴴ := rfl

namespace StringAtlas
open Rotor
variable {α ω ν : Type} [Fintype α] [DecidableEq α] [Fintype ω] [DecidableEq ω] [Fintype ν] [DecidableEq ν]

theorem blocks_mark (U : PairM α ω) (n : ℕ) (i j : ω) :
    blocks (mark U n) i j = blocks U i j ⊗ₖ (Rotor.flip^n) := by
  rw [mark,map_mul,blocks_aux,Matrix.mul_diagonal]
  change (blocks U i j ⊗ₖ (1:Mat (Fin 2)))*((1:Mat α) ⊗ₖ (Rotor.flip^n)) = _
  rw [← mul_kronecker_mul,mul_one,one_mul]

theorem mark_zero (U : PairM α ω) : mark U 0 = extendStar ω (auxStar α (Fin 2)) U := by
  simp [mark]

theorem mark_mul (U V : PairM α ω) (m n : ℕ) :
    mark U m*mark V n = mark (U*V) (m+n) := by
  refine blocks_ext fun i j => ?_
  rw [map_mul,Matrix.mul_apply,blocks_mark,map_mul,Matrix.mul_apply,pow_add]
  ext ⟨a,q⟩ ⟨b,r⟩
  rw [Matrix.sum_apply,kronecker_apply,Matrix.sum_apply,Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [blocks_mark,blocks_mark,← mul_kronecker_mul,kronecker_apply]

theorem mark_star (U : PairM α ω) (n : ℕ) : (mark U n)ᴴ = mark Uᴴ n := by
  refine blocks_ext fun i j => ?_
  rw [blocks_star,blocks_mark,blocks_mark,blocks_star,conjTranspose_kronecker,flip_pow_star]

theorem mark_even (U : PairM α ω) (n : ℕ) (he : Even n) : mark U n = mark U 0 := by
  rw [mark,mark,flip_pow,ite_eq_left he,pow_zero]

theorem mark_unit {U : PairM α ω} (n : ℕ) (hu : U*Uᴴ = 1 ∧ Uᴴ*U = 1) :
    mark U n*(mark U n)ᴴ = 1 ∧ (mark U n)ᴴ*mark U n = 1 := by
  rw [mark_star,mark_mul,mark_mul,hu.1,hu.2,mark_even _ (n+n) ⟨n,rfl⟩,mark_zero,map_one]
  exact ⟨rfl,rfl⟩

theorem mark_first (U : PairM α ω) (n : ℕ) :
    amplify (α × Fin 2) (auxStar ω ν) (mark U n) = mark (amplify α (auxStar ω ν) U) n := by
  refine blocks_ext fun i j => ?_
  rw [blocks_first,blocks_mark,blocks_first]
  simp only [onFirst,Matrix.of_apply,blocks_mark]
  split <;> simp

theorem mark_second (U : PairM α ν) (n : ℕ) :
    amplify (α × Fin 2) (siteStar ω ν) (mark U n) = mark (amplify α (siteStar ω ν) U) n := by
  refine blocks_ext fun i j => ?_
  rw [blocks_second,blocks_mark,blocks_second]
  simp only [onSecond,Matrix.of_apply,blocks_mark]
  split <;> simp

theorem mark_turn (U : PairM α ω) (n : ℕ) (X : Mat ω) :
    (mark U n)ᴴ*siteHom (α × Fin 2) ω X*mark U n = mark (Uᴴ*siteHom α ω X*U) 0 := by
  have hx : siteHom (α × Fin 2) ω X = mark (siteHom α ω X) 0 := by rw [mark_zero,extendStar_site]
  rw [mark_star,hx,mark_mul,mark_mul,add_zero,mark_even _ (n+n) ⟨n,rfl⟩]

theorem mark_joint (U : PairM α (ω × ν)) (V : PairM α ω) (R : PairM α ν) (m n : ℕ) :
    joint (mark U (m+n)) (mark V m) (mark R n) = mark (joint U V R) 0 := by
  rw [joint,joint,mark_first,mark_second,mark_star,mark_star,mark_mul,mark_mul]
  exact mark_even _ _ ⟨m+n,by omega⟩

namespace Frame

variable {S₁ J₁ : Triple (Mat ω)} {S₂ J₂ : Triple (Mat ν)} {J₀ : Triple (Mat (ω × ν))}
  {W₁ : StringAtlas S₁ J₁} {W₂ : StringAtlas S₂ J₂} {W : StringAtlas (Spin.pairSpin S₁ S₂) J₀}
  {K C : ℝ} {h m n : ℕ} (x : Frame W₁ W₂ W K h C) (hp : Spin.Pure S₁ m) (hq : Spin.Pure S₂ n) (hC : 0 ≤ C)

def doubled : Frame W₁ W₂ W K h C where
  α := x.α × Fin 2
  δ := x.δ
  pos := x.pos
  small := x.small
  G := x.G.doubled x.pos.le
  U := mark x.U (m+n)
  V := mark x.V m
  R := mark x.R n
  follows := x.follows.doubled (hp.pair hq) hC x.pos.le (by have := x.pos; positivity)
  first := x.first.doubled hp hC x.pos.le (by have := x.pos; positivity)
  second := x.second.doubled hq hC x.pos.le (by have := x.pos; positivity)
  unitary := mark_unit _ x.unitary
  unitary₁ := mark_unit _ x.unitary₁
  unitary₂ := mark_unit _ x.unitary₂

theorem doubled_join : (x.doubled hp hq hC).J = mark x.J 0 := mark_joint x.U x.V x.R m n

end Frame
end StringAtlas
end Kpz.Yangian.Corrected
