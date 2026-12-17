import Kpz.ThermalRegister.CutRows
import Kpz.ThermalTransport.ThermalSlide

/-!
# Local inclusions for a thermal cut

Each inclusion adjoins one register and conjugates by the sweep on
the specified half. The two maps into the common space preserve the
order of factors, the adjoint operation and the identity.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def turnBy (U X : Matrix ι ι ℂ) : Matrix ι ι ℂ := U * X * Uᴴ

omit [DecidableEq ι] in
lemma turnBy_comp (U V X : Matrix ι ι ℂ) :
    turnBy U (turnBy V X) = turnBy (U*V) X := by
  simp only [turnBy,conjTranspose_mul,Matrix.mul_assoc]

omit [DecidableEq ι] in
lemma turnBy_comm {U V : Matrix ι ι ℂ} (h : Commute U V) (X : Matrix ι ι ℂ) :
    turnBy U (turnBy V X) = turnBy V (turnBy U X) := by
  rw [turnBy_comp,h.eq,← turnBy_comp]

lemma turnBy_remove {U : Matrix ι ι ℂ} (hu : Uᴴ * U = 1) (X : Matrix ι ι ℂ) :
    turnBy Uᴴ (turnBy U X) = X := by
  rw [turnBy_comp,hu,turnBy,Matrix.one_mul,conjTranspose_one,Matrix.mul_one]

lemma turnBy_restore {U : Matrix ι ι ℂ} (hu : U * Uᴴ = 1) (X : Matrix ι ι ℂ) :
    turnBy U (turnBy Uᴴ X) = X := by
  rw [turnBy_comp,hu,turnBy,Matrix.one_mul,conjTranspose_one,Matrix.mul_one]

omit [DecidableEq ι] in
lemma turnBy_add (U X Y : Matrix ι ι ℂ) : turnBy U (X+Y) = turnBy U X + turnBy U Y := by
  rw [turnBy,turnBy,turnBy,Matrix.mul_add,Matrix.add_mul]

lemma turnBy_mul {U : Matrix ι ι ℂ} (hu : Uᴴ * U = 1) (X Y : Matrix ι ι ℂ) :
    turnBy U (X*Y) = turnBy U X * turnBy U Y := by
  simp only [turnBy,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul]

omit [DecidableEq ι] in
lemma turnBy_star (U X : Matrix ι ι ℂ) : turnBy U Xᴴ = (turnBy U X)ᴴ := by
  simp only [turnBy,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

lemma turnBy_move {U X Y : Matrix ι ι ℂ} (hu : U * Uᴴ = 1)
    (h : SemiconjBy U X Y) : turnBy U X = Y := by
  rw [turnBy,h.eq,Matrix.mul_assoc,hu,Matrix.mul_one]

lemma turnBy_gibbs {U : Matrix ι ι ℂ} (hu : Uᴴ * U = 1) (β : ℝ) (H X : Matrix ι ι ℂ) :
    gibbs H β X = gibbs (turnBy U H) β (turnBy U X) := by
  have he : SemiconjBy U H (turnBy U H) := by
    rw [SemiconjBy,turnBy,Matrix.mul_assoc _ Uᴴ,hu,Matrix.mul_one]
  rw [← slide_gibbs β _ hu (mul_eq_one_comm.mp hu) he]
  exact congrArg (gibbs H β) (by simpa only [turnBy,conjTranspose_conjTranspose] using
    (turnBy_remove hu X).symm)

def turnHom (U : Matrix ι ι ℂ) (hu : Uᴴ * U = 1) : Matrix ι ι ℂ →⋆ₐ[ℂ] Matrix ι ι ℂ where
  toFun := turnBy U
  map_zero' := by rw [turnBy,Matrix.mul_zero,Matrix.zero_mul]
  map_add' := turnBy_add U
  map_one' := by rw [turnBy,Matrix.mul_one,mul_eq_one_comm.mp hu]
  map_mul' := turnBy_mul hu
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one,turnBy,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_one,mul_eq_one_comm.mp hu]
  map_star' := turnBy_star U

end

lemma turnBy_left (U X : Joint α d n) :
    turnBy (eA2 γ U) (eA2 γ X) = eA2 γ (turnBy U X) := by
  rw [turnBy,turnBy,map_mul,map_mul,eA2_conjTranspose]

lemma turnBy_right (U X : Joint γ d n) :
    turnBy (eB2 α U) (eB2 α X) = eB2 α (turnBy U X) := by
  rw [turnBy,turnBy,map_mul,map_mul,eB2_conjTranspose]

lemma left_unit {U : Joint α d n} (hu : Uᴴ * U = 1) :
    (eA2 γ U)ᴴ * eA2 γ U = 1 := by
  rw [← eA2_conjTranspose,← map_mul,hu,map_one]

lemma right_unit {U : Joint γ d n} (hu : Uᴴ * U = 1) :
    (eB2 α U)ᴴ * eB2 α U = 1 := by
  rw [← eB2_conjTranspose,← map_mul,hu,map_one]

def includeRight (R : Gate α d) (k : ℕ) : Joint γ d n →⋆ₐ[ℂ] Joint (α × γ) d n :=
  (turnHom (eA2 γ (tailRow R k))ᴴ (by rw [conjTranspose_conjTranspose]
                                      exact mul_eq_one_comm.mp (left_unit (tail_unit R k).1))).comp
    { eB2 α with map_star' := fun X => eB2_conjTranspose X }

def includeLeft (S : Gate γ d) (k : ℕ) : Joint α d n →⋆ₐ[ℂ] Joint (α × γ) d n :=
  (turnHom (eB2 α (S.Uk k)) (right_unit (S.Uk_unitary k).1)).comp
    { eA2 γ with map_star' := fun X => eA2_conjTranspose X }

lemma includeRight_apply (R : Gate α d) (k : ℕ) (X : Joint γ d n) :
    includeRight R k X = turnBy (eA2 γ (tailRow R k))ᴴ (eB2 α X) := rfl

lemma includeLeft_apply (S : Gate γ d) (k : ℕ) (X : Joint α d n) :
    includeLeft S k X = turnBy (eB2 α (S.Uk k)) (eA2 γ X) := rfl

end Auxiliary
end Kpz.ThermalTransport
