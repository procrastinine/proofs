import Kpz.Profile.ScatterQuadraticWeight
import Kpz.Profile.ScatterAction

/-!
# The mixed quadratic element on two rectangular factors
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

def coupling (X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ))
    (Y : Matrix (Fin d) (Fin d) (Matrix κ κ ℂ)) :=
  ∑ i, ∑ j, auxHom ι κ (X i j) * siteHom ι κ (Y j i)

lemma coupled :
    quadratic (diagonalAction X Y) = auxHom ι κ (quadratic X) +
      siteHom ι κ (quadratic Y) + (2:ℂ) • coupling X Y := by
  have ht : ∑ i, ∑ j, siteHom ι κ (Y i j) * auxHom ι κ (X j i) =
      coupling X Y := by
    rw [sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (aux_site_comm (X i j) (Y j i)).symm
  simp only [quadratic,diagonalAction_apply,add_mul,mul_add,Finset.sum_add_distrib,map_sum,
    map_mul,ht,show (2 : ℂ) = 1+1 by norm_num,add_smul,one_smul,coupling]
  abel

lemma scalar (R : RectangleModule ι d a s) :
    quadratic R.X = (value (level a s : Fin d → ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  obtain ⟨c,hc⟩ := R.commutant (quadratic R.X) (quad_comm R.bracket)
  have h := value_on R.bracket R.toPrimitive.highest (by intro i; simp)
  simp only [Complex.ofReal_re,hc,smul_mulVec,one_mulVec] at h
  have hh := congrArg (fun x => star R.ξ ⬝ᵥ x) h
  simp only [dotProduct_smul,R.unit,smul_eq_mul,mul_one] at hh
  rw [hc,hh]

def amount (a s b m : ℕ) (w : Fin d → ℝ) :=
  (value w - value (level a s : Fin d → ℝ) - value (level b m : Fin d → ℝ))/2

lemma coupled_value (R : RectangleModule ι d a s) (D : RectangleModule κ d b m)
    (j : Label (diagonalAction R.X D.X)) :
    coupling R.X D.X * P (diagonalAction R.X D.X) j.val =
      (amount a s b m (fun i => (j.val i).re) : ℂ) • P (diagonalAction R.X D.X) j.val := by
  have h := value_sector (diagonalAction_bracket R.bracket D.bracket)
    (diagonalAction_star R.herm D.herm) j
  rw [coupled,scalar R,scalar D,map_smul,map_smul,map_one,map_one,
    add_mul,add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul] at h
  unfold amount
  push_cast
  linear_combination (norm := module) (1/2 : ℂ) • h

end Sectors
end Kpz.Profile.Scatter
