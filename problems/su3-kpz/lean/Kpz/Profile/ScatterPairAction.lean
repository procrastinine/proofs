import Kpz.Profile.ScatterCreation

/-!
# The diagonal action on two registers

The sum of the generators acts by the ordinary tensor product rule.
Moving a raising operator to a highest bra then expresses a transfer
in the first register as minus the corresponding transfer in the
second register.
-/

noncomputable section

open Matrix Kpz.CurrentBound Kpz.Lax
open scoped ComplexOrder

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {d : ℕ}

def diagonalAction (X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ))
    (Y : Matrix (Fin d) (Fin d) (Matrix κ κ ℂ)) :=
  (auxHom ι κ).mapMatrix X + (siteHom ι κ).mapMatrix Y

variable {X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)}
  {Y : Matrix (Fin d) (Fin d) (Matrix κ κ ℂ)}

lemma diagonalAction_apply (i j : Fin d) :
    diagonalAction X Y i j = auxHom ι κ (X i j) + siteHom ι κ (Y i j) := rfl

lemma diagonalAction_bracket (hx : Brackets X X) (hy : Brackets Y Y) :
    Brackets (diagonalAction X Y) (diagonalAction X Y) :=
  product_linear (hx.extend _) (hy.extend _) (fun i j k l => aux_site_comm (X i j) (Y k l))

lemma diagonalAction_star (hx : Xᴴ = X) (hy : Yᴴ = Y) :
    (diagonalAction X Y)ᴴ = diagonalAction X Y := by
  ext i j : 1
  rw [conjTranspose_apply]
  change (diagonalAction X Y j i)ᴴ = _
  rw [diagonalAction_apply, diagonalAction_apply, conjTranspose_add, conjTranspose_auxHom,
    conjTranspose_siteHom, show (X j i)ᴴ = X i j by exact congrArg (fun M => M i j) hx,
    show (Y j i)ᴴ = Y i j by exact congrArg (fun M => M i j) hy]

lemma diagonalAction_tensor (i j : Fin d) (u : ι → ℂ) (v : κ → ℂ) :
    diagonalAction X Y i j *ᵥ pairVector u v =
      pairVector (X i j *ᵥ u) v + pairVector u (Y i j *ᵥ v) := by
  rw [diagonalAction_apply, add_mulVec, pairVector_aux, pairVector_site]

def vectorTest (w : ι → ℂ) : (ι → ℂ) →ₗ[ℂ] ℂ where
  toFun v := star w ⬝ᵥ v
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

omit [DecidableEq ι] in
lemma vectorTest_apply (w v : ι → ℂ) : vectorTest w v = star w ⬝ᵥ v := rfl

omit [DecidableEq ι] in
lemma vectorTest_nonzero {w : ι → ℂ} (hw : w ≠ 0) : vectorTest w ≠ 0 := by
  intro h
  exact hw (dotProduct_star_self_eq_zero.mp (show vectorTest w w = 0 by rw [h]; rfl))

lemma Extremal.lower_bra {w : ι → ℂ} {b : Fin d → ℂ} (h : Extremal X w b)
    (hx : Xᴴ = X) {i j : Fin d} (hij : i < j) (v : ι → ℂ) :
    vectorTest w (X i j *ᵥ v) = 0 := by
  have hs : (X j i)ᴴ = X i j := congrArg (fun M => M i j) hx
  rw [vectorTest_apply, ← hs, ← dot_mulVec_conj, h.kill j i hij, star_zero, zero_dotProduct]

lemma Extremal.pull {w : ι × κ → ℂ} {b : Fin d → ℂ} (h : Extremal (diagonalAction X Y) w b)
    (hx : Xᴴ = X) (hy : Yᴴ = Y) {i j : Fin d} (hij : i < j) (u : ι → ℂ) (v : κ → ℂ) :
    vectorTest w (pairVector (X i j *ᵥ u) v) +
      vectorTest w (pairVector u (Y i j *ᵥ v)) = 0 := by
  rw [← map_add, ← diagonalAction_tensor]
  exact h.lower_bra (diagonalAction_star hx hy) hij _

end Kpz.Profile.Scatter
