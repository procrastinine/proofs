import Kpz.Profile.ScatterSectorSelection
import Kpz.Profile.ScatterAction

/-!
# Selection rules on the two registers

The sum of the spins preserves every highest-weight sector. Their
difference transforms in the same way as the matrix units and
therefore obeys the root selection rule.
-/

noncomputable section

open Matrix Kpz.Lax Finset
open scoped ComplexOrder

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {d a s : ℕ}
  {b m : ℕ}
  {X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)}
  {Y : Matrix (Fin d) (Fin d) (Matrix κ κ ℂ)}

open Kpz.CurrentBound
open scoped Kronecker

namespace Sectors

def difference (X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ))
    (Y : Matrix (Fin d) (Fin d) (Matrix κ κ ℂ)) :=
  (auxHom ι κ).mapMatrix X - (siteHom ι κ).mapMatrix Y

lemma bracket_left {A B : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)}
    (h : Brackets A A) (he : Independent A B) : Brackets (A+B) A := by
  intro i j k l
  rw [Matrix.add_apply,add_mul,mul_add,← (he k l i j).eq,add_sub_add_right_eq_sub]
  exact h i j k l

lemma difference_bracket (hx : Brackets X X) (hy : Brackets Y Y) :
    Brackets (diagonalAction X Y) (difference X Y) := by
  have h : Independent ((auxHom ι κ).mapMatrix X) ((siteHom ι κ).mapMatrix Y) :=
    fun i j k l => aux_site_comm (X i j) (Y k l)
  apply Brackets.sub
  · exact bracket_left (hx.extend _) h
  · rw [diagonalAction,add_comm]
    exact bracket_left (hy.extend _) h.symm

lemma contract_comm {A : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)}
    (hb : Brackets A A) (hh : Aᴴ = A) (ν : Fin d → ℂ)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    Commute (P A ν) (contract M A) := by
  change _ * _ = _ * _
  simp only [contract,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    (comm hb hh ν _ _).eq]

lemma contract_distance {A B : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)}
    (hb : Brackets A A) (hh : Aᴴ = A) (h : Brackets A B)
    {μ ν : Fin d → ℂ} {M : Matrix (Fin d) (Fin d) ℂ} {c : ℂ}
    (hz : P A ν * (c • contract M B) * P A μ ≠ 0) :
    let w := (fun r => (ν r).re) - (fun r => (μ r).re)
    w ⬝ᵥ w ≤ 2 := by
  by_contra he
  apply hz
  rw [Matrix.mul_smul,Matrix.smul_mul,contract]
  simp only [Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  have hv (i j : Fin d) : P A ν * B i j * P A μ = 0 :=
    by_contra fun hn => he (distance hb hh h hn)
  simp only [hv,smul_zero,sum_const_zero]

lemma total (R : RectangleModule ι d a s) (D : RectangleModule κ d b m)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    contract M (diagonalAction R.X D.X) =
      auxHom ι κ (R.action M) + siteHom ι κ (D.action M) := by
  change _ = auxHom ι κ (contract M R.X) + siteHom ι κ (contract M D.X)
  simp only [contract,diagonalAction_apply,smul_add,sum_add_distrib,map_sum,map_smul]

lemma relative (R : RectangleModule ι d a s) (D : RectangleModule κ d b m)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    contract M (difference R.X D.X) =
      auxHom ι κ (R.action M) - siteHom ι κ (D.action M) := by
  change _ = auxHom ι κ (contract M R.X) - siteHom ι κ (contract M D.X)
  simp only [contract,difference,Matrix.sub_apply,AlgHom.mapMatrix_apply,Matrix.map_apply,
    smul_sub,sum_sub_distrib,map_sum,map_smul]

end Sectors
end Kpz.Profile.Scatter
