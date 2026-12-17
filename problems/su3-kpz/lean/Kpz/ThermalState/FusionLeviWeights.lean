import Kpz.ThermalState.FusionLeviCounts
import Kpz.Profile.ScatterLeadingVector
import Kpz.ThermalDefect.RectangularPlacement

/-!
# Highest weights of a pair of arbitrary rectangular spins

Projection onto the first highest line gives a nonzero vector in the
second spin. In its tensor realization an extremal coefficient has
complementary multiplicities in each pair of reflected positions.
Interchanging the two spins gives the second width bound.
-/

noncomputable section

open Kpz.Lax Matrix Equiv Finset Kpz.Profile.Scatter
open scoped BigOperators ComplexOrder

namespace Kpz.ThermalState.Fusion

variable {d b m : ℕ} {ψ : Cfg d (b*m) → ℂ}

namespace Levi

variable {a : ℕ} {w : Cfg d (b*m)} {p q : Fin (b*m)}

open Kpz.Profile Kpz.ThermalDefect.Slots

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {s : ℕ} {z : ι × κ → ℂ} {μ : Fin d → ℂ}

structure Weight (a s : ℕ) (μ : Fin d → ℂ) (w : Cfg d (b*m)) : Prop extends Letters a w where
  diag : ∀ i : Fin d, μ i = (Scatter.level a s i : ℂ) + count w i.val

lemma eigenvalue {c : ℂ} {i : Fin d} (hw : ψ w ≠ 0)
    (h : Gfull d (b*m) i i *ᵥ ψ = c • ψ) : c = (count w i.val : ℂ) := by
  have he := congrFun h w
  rw [matrix_unit,Pi.smul_apply,smul_eq_mul] at he
  have hs : (∑ j ∈ fibre w i, ψ (Function.update w j i)) =
      ∑ _ ∈ fibre w i, ψ w := by
    refine sum_congr rfl fun j hj => ?_
    rw [←mem_fibre.mp hj,Function.update_eq_self]
  rw [hs,sum_const,nsmul_eq_mul] at he
  rw [count_fin]
  exact (mul_right_cancel₀ hw he).symm

theorem leading_slots (R : RectangleModule ι d a s) (D : RectangleModule κ d b m)
    (hb : b ≤ d) (hz : z ≠ 0) (hw : Extremal (diagonalAction R.X D.X) z μ) :
    ∃ ψ : Cfg d (b*m) → ℂ, ψ ≠ 0 ∧ OnPath ψ ∧ Highest a ψ ∧
      ∀ i : Fin d, Gfull d (b*m) i i *ᵥ ψ = (μ i - Scatter.level a s i : ℂ) • ψ := by
  obtain ⟨y,hn,_,hy,hk⟩ := R.leadingVector D.herm hw hz
  obtain ⟨j,hj,he,ht⟩ := path_embedding D hb
  have eq (i r : Fin d) : Gfull d (b*m) i r *ᵥ j *ᵥ y = j *ᵥ D.X r i *ᵥ y := by
    rw [mulVec_mulVec,mulVec_mulVec,ht]
    rfl
  refine ⟨j *ᵥ y,?_,(he _).mp ?_,?_,?_⟩
  · intro h
    apply hn
    have h' := congrArg (jᴴ *ᵥ ·) h
    rwa [mulVec_mulVec,hj,one_mulVec,mulVec_zero] at h'
  · rw [mulVec_mulVec,Matrix.mul_assoc,hj,Matrix.mul_one]
  · intro i r hir hl
    rw [eq,hk _ _ hir hl,mulVec_zero]
  · intro i
    rw [eq,hy,mulVec_smul]

theorem weight (R : RectangleModule ι d a s) (D : RectangleModule κ d b m)
    (hb : b ≤ d) (hz : z ≠ 0) (hw : Extremal (diagonalAction R.X D.X) z μ) :
    ∃ w : Cfg d (b*m), Weight a s μ w := by
  obtain ⟨ψ,hn,hp,hk,hd⟩ := leading_slots R D hb hz hw
  obtain ⟨w,h⟩ := maximal_exists a hn
  refine ⟨w,h.letters hb hp hk,fun i => ?_⟩
  exact (sub_eq_iff_eq_add'.mp (eigenvalue h.ne (hd i)))

theorem weights (R : RectangleModule ι d a s) (D : RectangleModule κ d b m)
    (ha : a ≤ d) (hb : b ≤ d) (hz : z ≠ 0) (hw : Extremal (diagonalAction R.X D.X) z μ) :
    (∃ w : Cfg d (b*m), Weight a s μ w) ∧ (∃ v : Cfg d (a*s), Weight b m μ v) := by
  refine ⟨weight R D hb hz hw,weight D R ha ?_ hw.flip⟩
  intro h
  exact hz (funext fun p => congrFun h (Prod.swap p))

end Levi
end Kpz.ThermalState.Fusion
