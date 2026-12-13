import Kpz.Profile.CoherentFrame

/-!
# A common exchange equation for width and rapidity changes

Write A and B for the two centered spins and U for their exchange.
Evaluating the intertwining identity at two spectral parameters first
gives conservation of A+B. If X = U†AU − B and δ is the rapidity
difference, the remaining coefficient gives
  (A+B+iδ)X = A²−B²+iδ(A−B).
This treats equal and consecutive widths in one calculation.
-/

noncomputable section

open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows.Gate
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.Cut.Contact

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A B T X : Matrix ι ι ℂ} {s t δ : ℝ}


variable {U : Matrix ι ι ℂ} {u v : ℝ}

def factor (A : Matrix ι ι ℂ) (u : ℝ) (z : ℂ) :=
  (z+(u:ℂ)) • (1 : Matrix ι ι ℂ) + Complex.I • A

lemma product (A B : Matrix ι ι ℂ) (u v : ℝ) (z : ℂ) :
    factor A u z * factor B v z =
      ((z+u)*(z+v)) • (1 : Matrix ι ι ℂ) +
        ((z+u)*Complex.I) • (A+B) -
        (A*B + (Complex.I*((u-v:ℝ):ℂ)) • A) := by
  simp only [factor,Matrix.add_mul,Matrix.mul_add,smul_mul_smul_comm,Matrix.one_mul,
    Matrix.mul_one,Complex.I_mul_I,Complex.ofReal_sub]
  module

lemma product_rev (A B : Matrix ι ι ℂ) (u v : ℝ) (z : ℂ) :
    factor B v z * factor A u z =
      ((z+u)*(z+v)) • (1 : Matrix ι ι ℂ) +
        ((z+u)*Complex.I) • (A+B) -
        (B*A + (Complex.I*((u-v:ℝ):ℂ)) • A) := by
  simp only [factor,Matrix.add_mul,Matrix.mul_add,smul_mul_smul_comm,Matrix.one_mul,
    Matrix.mul_one,Complex.I_mul_I,Complex.ofReal_sub]
  module

def Exchange (A B U : Matrix ι ι ℂ) (u v : ℝ) : Prop :=
  ∀ z : ℂ, U * (factor A u z * factor B v z) = (factor B v z * factor A u z) * U

lemma Exchange.remaining (he : Exchange A B U u v) :
    U * (A*B + (Complex.I*((u-v:ℝ):ℂ)) • A) =
      (B*A + (Complex.I*((u-v:ℝ):ℂ)) • A) * U := by
  have h := he (-(u:ℂ))
  rw [product,product_rev] at h
  simpa only [neg_add_cancel,zero_mul,zero_smul,add_zero,zero_sub,Matrix.mul_neg,
    Matrix.neg_mul,neg_inj] using h

lemma Exchange.total (he : Exchange A B U u v) : U*(A+B) = (A+B)*U := by
  have h := he (1-(u:ℂ))
  rw [product,product_rev,sub_add_cancel,one_mul,one_mul,Matrix.mul_sub,Matrix.sub_mul,
    he.remaining,sub_left_inj,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,add_right_inj,Matrix.mul_smul,Matrix.smul_mul] at h
  exact smul_right_injective _ Complex.I_ne_zero h

lemma Exchange.shifted (he : Exchange A B U u v) (hu : Uᴴ * U = 1)
    (hA : A*A = ((s:ℂ)^2) • 1) :
    (A+B)*(Uᴴ*A*U) + (Complex.I*((u-v:ℝ):ℂ)) • (Uᴴ*A*U) =
      A*(A+B) + (Complex.I*((u-v:ℝ):ℂ)) • A := by
  have h : (A+B)*Uᴴ = Uᴴ*(A+B) := by
    apply (IsUnit.of_mul_eq_one Uᴴ (mul_eq_one_comm.mp hu)).mul_left_cancel
    rw [← Matrix.mul_assoc,he.total,Matrix.mul_assoc,mul_eq_one_comm.mp hu,
      Matrix.mul_one,← Matrix.mul_assoc,mul_eq_one_comm.mp hu,Matrix.one_mul]
  let c := Complex.I*((u-v:ℝ):ℂ)
  calc
    _ = Uᴴ*((A+B)*A + c • A)*U := by
      rw [Matrix.mul_add,Matrix.add_mul _ _ U,Matrix.mul_smul,Matrix.smul_mul]
      simp only [← Matrix.mul_assoc,h,c]
    _ = Uᴴ*(A*A + (B*A + c • A))*U := by rw [Matrix.add_mul,add_assoc]
    _ = Uᴴ*(U*(A*A + (A*B + c • A))) := by
      have h' : A*A*U = U*(A*A) := by
        rw [hA,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
      rw [Matrix.mul_assoc,Matrix.add_mul,h',Matrix.mul_add U,he.remaining]
    _ = _ := by
      rw [← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_add,add_assoc]

theorem Exchange.equation (he : Exchange A B U u v) (hu : Uᴴ * U = 1)
    (hA : A*A = ((s:ℂ)^2) • 1) (hB : B*B = ((t:ℂ)^2) • 1) :
    (A+B)*(Uᴴ*A*U - B) + (Complex.I*((u-v:ℝ):ℂ)) • (Uᴴ*A*U - B) =
      ((s:ℂ)^2-(t:ℂ)^2) • 1 + (Complex.I*((u-v:ℝ):ℂ)) • (A-B) := by
  rw [Matrix.mul_sub,smul_sub,sub_add_sub_comm,he.shifted hu hA,Matrix.mul_add,
    Matrix.add_mul,hA,hB,sub_smul,smul_sub]
  abel

end Kpz.Profile.Cut.Contact
