import Kpz.ThermalCurrent.VertexLaurentTable

/-!
# The fresh linear term with a physical matrix argument

At order two, contraction between two matrix factors pairs the two
Lie generators, even in the presence of an intervening matrix of
earlier register coefficients.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent.Laurent

universe u

variable {I : Type u} {α β : I → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    {d N k l n m p : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary

variable {B : ∀ i, Series (α i) d} {M : Exchange α β}
    {X Y Z : Family (Pair α β)} {ε : Scale I}

variable {τ : Scale I} {J : Noise τ β N} {P Q : Data α N}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {A D L : Table α ι} {R S T : Table β ι}
    {U W H : Table (Pair α β) ι}

abbrev fixed (α : I → Type) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] :
    Mat ι →ₐ[ℂ] Table α ι :=
  (Algebra.ofId ℂ (Family α)).mapMatrix

lemma fixed_apply (X : Mat ι) (i j : ι) : fixed α X i j = X i j • (1:Family α) :=
  by
    change algebraMap ℂ (Family α) (X i j) = _
    rw [Algebra.algebraMap_eq_smul_one]

lemma earlier_fixed (X : Mat ι) : earlierTable β (fixed α X) = fixed (Pair α β) X := by
  ext i j : 1
  rw [earlier_apply,fixed_apply,fixed_apply,map_smul,map_one]

lemma fresh_fixed (X : Mat ι) : freshTable α (fixed β X) = fixed (Pair α β) X := by
  ext i j : 1
  rw [fresh_apply,fixed_apply,fixed_apply,map_smul,map_one]

lemma fixed_star (X : Mat ι) : star (fixed α X) = fixed α Xᴴ := by
  ext i j : 1
  change star (fixed α X j i) = _
  rw [fixed_apply,star_smul,star_one,fixed_apply,conjTranspose_apply]

lemma fixed_bound (X : Mat ι) : TableBound τ 0 (fixed α X) := by
  intro i j
  rw [fixed_apply]
  exact (Bound.const (τ := τ) (X i j)).smul (.one (F := fun i => Mat (α i)))

lemma earlier_scalar (X : Family α) :
    earlierTable β (Matrix.scalar ι X) = Matrix.scalar ι (left β X) := by
  ext i j : 1
  simp only [earlier_apply,Matrix.scalar_apply,diagonal_apply]
  split <;> simp

lemma fresh_scalar (X : Family β) :
    freshTable α (Matrix.scalar ι X) = Matrix.scalar ι (right α X) := by
  ext i j : 1
  simp only [fresh_apply,Matrix.scalar_apply,diagonal_apply]
  split <;> simp

lemma scalar_earlier (X : Family β) (A : Table α ι) :
    Matrix.scalar ι (right α X) * earlierTable β A =
    earlierTable β A * Matrix.scalar ι (right α X) := by
  ext i j : 1
  rw [Matrix.scalar_apply,diagonal_mul,mul_diagonal,earlier_apply,(commute ..).eq]

lemma scalar_fixed (X : Family α) (D : Mat ι) :
    Matrix.scalar ι X * fixed α D = fixed α D * Matrix.scalar ι X := by
  ext i j : 1
  rw [Matrix.scalar_apply,diagonal_mul,mul_diagonal,fixed_apply,mul_smul_comm,
    smul_mul_assoc,mul_one,one_mul]

lemma average_scalar (Y : Family β) :
    average (Matrix.scalar ι (right α Y)) = mean Y • (1:Table (Pair α β) ι) := by
  ext i j : 1
  rw [average_apply,Matrix.scalar_apply,diagonal_apply,Matrix.smul_apply,Matrix.one_apply]
  split
  · exact expect_mean _
  simp

lemma scalar_bound {X : Family α} (hx : Bound τ k X) :
    TableBound τ k (Matrix.scalar ι X) := by
  intro i j
  rw [Matrix.scalar_apply,diagonal_apply]
  split
  · exact hx
  exact .zero

lemma scalar_star (X : Family α) :
    star (Matrix.scalar ι X) = Matrix.scalar ι (dagger X) := by
  ext i j : 1
  change star (Matrix.scalar ι X j i) = _
  rw [Matrix.scalar_apply,diagonal_apply,Matrix.scalar_apply,diagonal_apply]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    rfl
  simp [hij,Ne.symm hij]

namespace Noise

variable (J : Noise τ β N) {D E : Fin N → Mat ι}

def symbol (D : Fin N → Mat ι) : Table β ι :=
  ∑ a, fixed β (D a) * Matrix.scalar ι (J.F a)

lemma symbol_bound (D : Fin N → Mat ι) : TableBound τ 1 (J.symbol D) := by
  intro i j
  rw [symbol,Matrix.sum_apply]
  exact Bound.sum fun a _ => ((fixed_bound _).mul (scalar_bound (J.size a))) i j

lemma symbol_skew (hd : ∀ a, (D a)ᴴ = D a) : star (J.symbol D) = -J.symbol D := by
  simp only [symbol,star_sum,star_mul,fixed_star,scalar_star,J.skew,map_neg,neg_mul,hd,
    scalar_fixed,sum_neg_distrib]

lemma mix (A : Table α ι) (D : Fin N → Mat ι) :
    freshTable α (J.symbol D) * earlierTable β A =
      ∑ a, earlierTable β (fixed α (D a) * A) * Matrix.scalar ι (right α (J.F a)) := by
  rw [symbol,map_sum,sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul,map_mul,fresh_fixed,fresh_scalar,earlier_fixed,mul_assoc,scalar_earlier,mul_assoc]

lemma mix_right (A : Table α ι) (D : Fin N → Mat ι) :
    earlierTable β A * freshTable α (J.symbol D) =
      ∑ a, earlierTable β (A * fixed α (D a)) * Matrix.scalar ι (right α (J.F a)) := by
  rw [symbol,map_sum,mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul,map_mul,fresh_fixed,fresh_scalar,earlier_fixed,mul_assoc]

lemma pair (A : Table α ι) (D E : Fin N → Mat ι) :
    average (freshTable α (J.symbol D) * earlierTable β A * freshTable α (J.symbol E)) =
      (J.μ + J.μ) • earlierTable β (∑ a, fixed α (D a) * A * fixed α (E a)) := by
  rw [mul_assoc,J.mix_right A E]
  rw [mul_sum,map_sum,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← mul_assoc,J.mix,sum_mul,map_sum,Finset.sum_eq_single b]
  · rw [mul_assoc,← map_mul,← map_mul,average_left,average_scalar,
      J.covariance,ite_eq_left rfl,mul_smul_comm,mul_one,mul_assoc]
  · intro a _ ha
    rw [mul_assoc,← map_mul,← map_mul,average_left,average_scalar,
      J.covariance,ite_eq_right ha,zero_smul,mul_zero]
  exact fun h => (h (mem_univ _)).elim

end Noise
end Kpz.ThermalCurrent.Laurent
