import Kpz.Profile.ScatterPrimitive
import Kpz.Rows.Stack

/-!
# Adding rectangular columns

A product of highest vectors of the same height has the sum of the
two widths. The generated cyclic subspace will be selected only after
forming the full tensor product, so this step requires no decomposition
of tensor products into irreducibles.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.Rows

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {d a s t : ℕ}

lemma RectangleVector.join {X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)}
    {Y : Matrix (Fin d) (Fin d) (Matrix κ κ ℂ)} {ξ : ι → ℂ} {η : κ → ℂ}
    (hx : RectangleVector a s X ξ) (hy : RectangleVector a t Y η) :
    RectangleVector a (s + t) ((auxHom ι κ).mapMatrix X + (siteHom ι κ).mapMatrix Y)
      (pairVector ξ η) := by
  have he (i j : Fin d) :
      ((auxHom ι κ).mapMatrix X + (siteHom ι κ).mapMatrix Y) i j *ᵥ pairVector ξ η =
        tensorLeft η (X i j *ᵥ ξ) + tensorRight ξ (Y i j *ᵥ η) := by
    rw [Matrix.add_apply, add_mulVec, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.map_apply, pairVector_aux, pairVector_site]
    rfl
  constructor
  · intro i hi j
    rw [he, hx.outside i hi, hy.outside i hi, map_zero, map_zero, add_zero]
  intro j hj i
  rw [he, hx.inside j hj, hy.inside j hj]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, map_smul, map_smul, Nat.cast_add,
      add_smul]
    rfl
  rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, map_zero, map_zero, add_zero]

lemma adjoint_extend {X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)} (h : Xᴴ = X)
    (f : Matrix ι ι ℂ →ₐ[ℂ] Matrix κ κ ℂ) (hf : ∀ A, (f A)ᴴ = f Aᴴ) :
    (f.mapMatrix X)ᴴ = f.mapMatrix X := by
  apply Matrix.ext
  intro i j
  have he : (X j i)ᴴ = X i j := congrArg (fun Z => Z i j) h
  change (f (X j i))ᴴ = f (X i j)
  rw [hf, he]

namespace Primitive

def emptyColumn (d a : ℕ) : Primitive Unit d a 0 where
  X := 0
  ξ := fun _ => 1
  herm := conjTranspose_zero
  bracket := by intro i j k l; simp
  unit := by simp [dotProduct]
  hw := by constructor <;> intros <;> simp

def join (A : Primitive ι d a s) (B : Primitive κ d a t) :
    Primitive (ι × κ) d a (s + t) where
  X := (auxHom ι κ).mapMatrix A.X + (siteHom ι κ).mapMatrix B.X
  ξ := pairVector A.ξ B.ξ
  herm := by
    rw [conjTranspose_add, adjoint_extend A.herm _ conjTranspose_auxHom,
      adjoint_extend B.herm _ conjTranspose_siteHom]
  bracket := product_linear (A.bracket.extend _) (B.bracket.extend _)
    (fun i j k l => aux_site_comm (A.X i j) (B.X k l))
  unit := by rw [pairVector_norm, A.unit, B.unit, one_mul]
  hw := A.hw.join B.hw

/-- Use the same ordered register as the finite stack of rows. -/
def columns (A : Primitive ι d a 1) : ∀ n : ℕ, Primitive (Regs ι n) d a n
  | 0 => emptyColumn d a
  | n + 1 => by
    have p := A.join (columns A n)
    rw [Nat.add_comm 1 n] at p
    exact p

end Primitive

end Kpz.Profile.Scatter
