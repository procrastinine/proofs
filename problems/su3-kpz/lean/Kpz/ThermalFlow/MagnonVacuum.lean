import Kpz.Yangian.TorusSite
import Kpz.Yangian.RootOrbit

/-!
# The polarized line on a pair of sites

A Cartan generator in the interior of a chamber decreases strictly
under every lowering. Consequently its top eigenline on the tensor
square is the product of the top lines. This gives the vacuum energy
without any decomposition into irreducible sectors.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian.Magnon

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K}
    {x : Matrix (Fin d) Unit ℂ} {ν u ρ : I → ℝ} {f : K → ℕ} {h : Two d}

open RootBasis

def vacuum (x : Matrix (Fin d) Unit ℂ) : One d :=
  (expectation x 1)⁻¹ • (x*xᴴ)

lemma fixes (hn : x ≠ 0) : vacuum x * x = x := by
  have h : xᴴ*x = expectation x 1 • (1 : Matrix Unit Unit ℂ) := by
    ext i j
    change _ = ((xᴴ * (1 : One d) * x) () () • (1 : Matrix Unit Unit ℂ)) i j
    simp
  rw [vacuum,Matrix.smul_mul,Matrix.mul_assoc,h,Matrix.mul_smul,Matrix.mul_one,
    inv_smul_smul₀ (expectation_one hn)]

lemma vacuum_ne_zero (hn : x ≠ 0) : vacuum x ≠ 0 := by
  intro h
  have e := fixes hn
  rw [h,Matrix.zero_mul] at e
  exact hn e.symm

lemma vacuum_idem (hn : x ≠ 0) : vacuum x * vacuum x = vacuum x := by
  conv_lhs => rhs; unfold vacuum
  rw [Matrix.mul_smul,← Matrix.mul_assoc,fixes hn]
  rfl

lemma vacuum_herm (x : Matrix (Fin d) Unit ℂ) : (vacuum x)ᴴ = vacuum x := by
  have he : star (expectation x 1) = expectation x 1 := by
    change star ((xᴴ * (1 : One d) * x) () ()) = _
    rw [← conjTranspose_apply,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,conjTranspose_one]
    change _ = (xᴴ * (1 : One d) * x) () ()
    rw [Matrix.one_mul,Matrix.mul_one]
  rw [vacuum,conjTranspose_smul,conjTranspose_mul,conjTranspose_conjTranspose,star_inv₀,he]

lemma sandwich (x : Matrix (Fin d) Unit ℂ) (M : Two d) :
    ∃ z : ℂ, (vacuum x ⊗ₖ vacuum x) * M * (vacuum x ⊗ₖ vacuum x) =
      z • (vacuum x ⊗ₖ vacuum x) := by
  let a := (expectation x 1)⁻¹
  let X := x ⊗ₖ x
  let Y := xᴴ ⊗ₖ xᴴ
  let z := (Y*M*X) ((),()) ((),())
  have he : Y*M*X = z • (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ) := by
    ext i j
    rw [Subsingleton.elim i ((),()),Subsingleton.elim j ((),()),Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
  have h : vacuum x ⊗ₖ vacuum x = (a*a) • (X*Y) := by
    rw [vacuum,smul_kronecker,kronecker_smul,smul_smul,mul_kronecker_mul]
  refine ⟨(a*a)*z,?_⟩
  rw [h,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc X Y M,
    ← Matrix.mul_assoc _ X Y, Matrix.mul_assoc X (Y*M) X, he,Matrix.mul_smul,
    Matrix.mul_one,Matrix.smul_mul,smul_smul,smul_smul,smul_smul]
  congr 1
  ring

lemma vacuum_weight (hx : R.HighestColumn ν x) : R.HasWeight (vacuum x) ν := by
  intro a
  rw [vacuum,Matrix.mul_smul,← Matrix.mul_assoc,hx.cartan,Matrix.smul_mul,smul_comm]

lemma vacuum_raised (hx : R.HighestColumn ν x) (i : J) : R.E i * vacuum x = 0 := by
  rw [vacuum,Matrix.mul_smul,← Matrix.mul_assoc,hx.raised,Matrix.zero_mul,smul_zero]

lemma vacuum_lower (hx : R.HighestColumn ν x) (i : J) : vacuum x * R.F i = 0 := by
  rw [vacuum,Matrix.smul_mul,Matrix.mul_assoc,hx.lower_left,Matrix.mul_zero,smul_zero]

lemma vacuum_pair (hx : R.HighestColumn ν x) (u : I → ℝ) :
    (vacuum x ⊗ₖ vacuum x) * total (R.linearH u) =
      ((2 * (u ⬝ᵥ ν) : ℝ) : ℂ) • (vacuum x ⊗ₖ vacuum x) := by
  have he : vacuum x * R.linearH u = ((u ⬝ᵥ ν : ℝ):ℂ) • vacuum x := by
    have hg : (R.linearH u)ᴴ = R.linearH u := by
      simp [linearH,conjTranspose_sum,conjTranspose_smul,R.herm]
    simpa only [conjTranspose_mul,vacuum_herm,hg,conjTranspose_smul,Complex.star_def,
      Complex.conj_ofReal,dotProduct] using congrArg conjTranspose ((vacuum_weight hx).linear u)
  rw [total_apply,Matrix.mul_add,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.mul_one,
    he,smul_kronecker,kronecker_smul,← add_smul,two_mul,Complex.ofReal_add]

end Kpz.Yangian.Magnon
