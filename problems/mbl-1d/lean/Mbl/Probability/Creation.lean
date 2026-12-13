module

public import Mbl.Localization.FockBasis

/-!
# Filling complex one-particle modes

A creation operator raises the energy of a quadratic Hamiltonian by the
energy of its mode. This works in any finite representation of the
canonical anticommutation relations, with no choice of a full eigenbasis.
-/

@[expose] public section
noncomputable section

open Finset Matrix

namespace Mbl.Localization.CAR

variable {I B : Type*} [DecidableEq I] [Fintype I] [CStarAlgebra B] (F : CAR I B)

/-- Creation in a complex orbital. -/
def create (u : I → ℂ) : B := ∑ i, u i • star (F.c i)

/-- Number-conserving quadratic lift of a complex matrix. -/
def complexLift (H : Matrix I I ℂ) : B := ∑ i, ∑ j, H i j • (star (F.c i) * F.c j)

theorem complexLift_real (H : Matrix I I ℝ) :
    F.complexLift (H.map Complex.ofReal) = F.lift H := by
  simp only [complexLift, lift, Matrix.map_apply, Complex.coe_smul]

theorem complexLift_add (A H : Matrix I I ℂ) :
    F.complexLift (A + H) = F.complexLift A + F.complexLift H := by
  simp only [complexLift, Matrix.add_apply, add_smul, sum_add_distrib]

theorem complexLift_smul (c : ℂ) (H : Matrix I I ℂ) :
    F.complexLift (c • H) = c • F.complexLift H := by
  simp only [complexLift, Matrix.smul_apply, smul_eq_mul, smul_sum, mul_smul]

theorem complexLift_star (H : Matrix I I ℂ) :
    star (F.complexLift H) = F.complexLift Hᴴ := by
  simp only [complexLift, star_sum, star_smul, star_mul, star_star, conjTranspose_apply]
  exact sum_comm

theorem create_smul (c : ℂ) (u : I → ℂ) : F.create (c • u) = c • F.create u := by
  simp only [create, Pi.smul_apply, smul_eq_mul, smul_sum, mul_smul]

theorem mixed_create (u : I → ℂ) (i : I) :
    F.c i * F.create u + F.create u * F.c i = u i • (1 : B) := by
  simp only [create, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← sum_add_distrib, ← smul_add, F.mixed]
  simp [smul_ite]

theorem star_create (u v : I → ℂ) :
    star (F.create u) * F.create v + F.create v * star (F.create u) =
      (star u ⬝ᵥ v) • (1 : B) := by
  have he : star (F.create u) = ∑ i, star (u i) • F.c i := by
    simp only [create, star_sum, star_smul, star_star]
  simp only [he, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← sum_add_distrib, ← smul_add, F.mixed_create, smul_smul, dotProduct, Pi.star_apply, sum_smul]

lemma quadratic_create (i j : I) (u : I → ℂ) :
    (star (F.c i) * F.c j) * F.create u - F.create u * (star (F.c i) * F.c j) =
      u j • star (F.c i) := by
  have he (k : I) : star (F.c i) * F.c j * star (F.c k) -
      star (F.c k) * (star (F.c i) * F.c j) = if k = j then star (F.c i) else 0 := by
    by_cases hk : k = j <;> simpa [hk] using congrArg star (F.quadratic k j i)
  simp only [create, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← sum_sub_distrib, ← smul_sub, he]
  simp [smul_ite]

theorem complexLift_create (H : Matrix I I ℂ) (u : I → ℂ) :
    F.complexLift H * F.create u - F.create u * F.complexLift H = F.create (H *ᵥ u) := by
  unfold complexLift
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← sum_sub_distrib, ← smul_sub, F.quadratic_create, smul_smul]
  simp only [create, mulVec, dotProduct, sum_smul]

open scoped Matrix.Norms.L2Operator

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (G : CAR I (Matrix κ κ ℂ))
    {u v : I → ℂ} {p : κ → ℂ} {H : Matrix I I ℂ} {e f : ℝ}

theorem vacuum_create (hp : G.Vacuum p) (u : I → ℂ) : star (G.create u) *ᵥ p = 0 := by
  simp only [create, star_sum, star_smul, star_star, sum_mulVec, smul_mulVec, hp.empty,
    smul_zero, sum_const_zero]

theorem vacuum_energy (hp : G.Vacuum p) (H : Matrix I I ℂ) : G.complexLift H *ᵥ p = 0 := by
  simp only [complexLift, sum_mulVec, smul_mulVec, ← mulVec_mulVec, hp.empty, mulVec_zero,
    smul_zero, sum_const_zero]

theorem create_unit (hu : star u ⬝ᵥ u = 1) (hp : star p ⬝ᵥ p = 1)
    (hempty : star (G.create u) *ᵥ p = 0) :
    star (G.create u *ᵥ p) ⬝ᵥ G.create u *ᵥ p = 1 := by
  have he := G.star_create u u
  rw [hu, one_smul] at he
  rw [star_mulVec, ← star_eq_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
    eq_sub_of_add_eq he, sub_mulVec, one_mulVec, ← mulVec_mulVec, hempty,
    mulVec_zero, sub_zero, hp]

theorem create_empty (huv : star u ⬝ᵥ v = 0) (hempty : star (G.create u) *ᵥ p = 0) :
    star (G.create u) *ᵥ G.create v *ᵥ p = 0 := by
  have he := G.star_create u v
  rw [huv, zero_smul] at he
  rw [mulVec_mulVec, eq_neg_of_add_eq_zero_left he, neg_mulVec, ← mulVec_mulVec, hempty,
    mulVec_zero, neg_zero]

theorem create_energy (hu : H *ᵥ u = (e : ℂ) • u) (hp : G.complexLift H *ᵥ p = (f : ℂ) • p) :
    G.complexLift H *ᵥ G.create u *ᵥ p = ((e + f : ℝ) : ℂ) • G.create u *ᵥ p := by
  have he := G.complexLift_create H u
  rw [hu, create_smul] at he
  rw [mulVec_mulVec, sub_eq_iff_eq_add.mp he, add_mulVec, smul_mulVec, ← mulVec_mulVec, hp,
    mulVec_smul, Complex.ofReal_add, add_smul]

end Mbl.Localization.CAR
