module

public import Quench.Potts.Columns.BlockReflection
public import Quench.Kubo.LightCone

/-!
# Evolving an observable on one factor of a split ring
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Spatial.Slab

open Matrix Heat
open scoped Classical

universe u
variable {C Y : Type u} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
  {β d : ℝ} {n l p : ℕ} {a : C → ℝ}

local notation "Ω" n:arg => (Fin n → C)
local notation "Op" n:arg => (Matrix (Fin n → C) (Fin n → C) ℂ)


open Kubo Kubo.Locality NormedSpace
open scoped Matrix.Norms.L2Operator

omit [Fintype C] in
theorem split_one (n l : ℕ) : join (1 : Op n) (1 : Op l) = 1 := by
  ext x y
  obtain ⟨⟨b,b'⟩,rfl⟩ := (Fin.appendEquiv n l).surjective x
  obtain ⟨⟨c,c'⟩,rfl⟩ := (Fin.appendEquiv n l).surjective y
  simp only [Matrix.one_apply,Equiv.apply_eq_iff_eq]
  change join _ _ (Fin.append b b') (Fin.append c c') = _
  rw [join_append,Matrix.one_apply,Matrix.one_apply]
  by_cases h : b = c <;> by_cases h' : b' = c' <;> simp [h,h']

omit [DecidableEq C] in
theorem join_mul (A D : Op n) (B E : Op l) :
    join A B * join D E = join (A*D) (B*E) := by
  ext x y
  rw [Matrix.mul_apply,← Equiv.sum_comp (Fin.appendEquiv n l),Fintype.sum_prod_type]
  conv_rhs => rw [join,of_apply,Matrix.mul_apply,Matrix.mul_apply,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  change join A B x (Fin.append i j) * join D E (Fin.append i j) y = _
  simp only [join,of_apply,Fin.append_left,Fin.append_right]
  ring

theorem commute (D : Op n) (E : Op l) : Commute (front l D) (back n E) := by
  rw [Commute,SemiconjBy,front,back,join_mul,join_mul,one_mul,one_mul,mul_one,mul_one]

omit [Fintype C] in
theorem front_real (l : ℕ) (r : ℝ) (D : Op n) :
    front l (r • D) = r • front l D := by
  ext x y
  simp [front,join,mul_assoc]

omit [Fintype C] in
theorem back_real (n : ℕ) (r : ℝ) (D : Op l) :
    back n (r • D) = r • back n D := by
  ext x y
  simp [back,join,mul_left_comm]

variable (C) in
def frontAlg (n l : ℕ) : (Op n) →ₐ[ℂ] (Op (n+l)) where
  toFun := front l
  map_one' := split_one n l
  map_mul' A B := by rw [front,front,front,join_mul,one_mul]
  map_zero' := by ext; simp [front,join]
  map_add' A B := by ext; simp [front,join,add_mul]
  commutes' z := by rw [Algebra.algebraMap_eq_smul_one,front_smul,
    show front l (1 : Op n) = 1 from split_one _ _,Algebra.algebraMap_eq_smul_one]

variable (C) in
def backAlg (n l : ℕ) : (Op l) →ₐ[ℂ] (Op (n+l)) where
  toFun := back n
  map_one' := split_one n l
  map_mul' A B := by rw [back,back,back,join_mul,one_mul]
  map_zero' := by ext; simp [back,join]
  map_add' A B := by ext; simp [back,join,mul_add]
  commutes' z := by rw [Algebra.algebraMap_eq_smul_one,back_smul,
    show back n (1 : Op l) = 1 from split_one _ _,Algebra.algebraMap_eq_smul_one]

theorem front_turn (l : ℕ) (A : Op n) (t : ℝ) :
    front l (Locality.turn A t) = Locality.turn (front l A) t := by
  let +nondep : NormedAlgebra ℚ (Op n) := NormedAlgebra.restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (Op (n+l)) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h (B : Op n) : front l (exp B) = exp (front l B) :=
    NormedSpace.map_exp (frontAlg C n l) (frontAlg C n l).toLinearMap.continuous_of_finiteDimensional B
  rw [Locality.turn,Locality.turn,h,front_real,front_smul]

theorem turn_join (A : Op n) (B : Op l) (t : ℝ) :
    Locality.turn (front l A + back n B) t = front l (Locality.turn A t) * Locality.turn (back n B) t := by
  rw [front_turn,Locality.turn,Locality.turn,Locality.turn,smul_add,smul_add]
  exact Matrix.exp_add_of_commute _ _
    (((((commute A B).smul_left _).smul_right _).smul_left _).smul_right _)

theorem evolve_join (A D : Op n) (B : Op l) (t : ℝ) :
    evolve (front l A + back n B) (front l D) t = front l (evolve A D t) := by
  have h (D : Op n) : Commute (Locality.turn (back n B) t) (front l D) :=
    (((commute D B).symm.smul_left _).smul_left _).exp_left
  have hinv : Locality.turn (back n B) t * Locality.turn (back n B) (-t) = 1 := by
    simpa using Locality.inverse (back n B) (-t)
  have hmul (X Y : Op n) : front l (X * Y) = front l X * front l Y := map_mul (frontAlg C n l) X Y
  rw [evolve,turn_join,turn_join,Matrix.mul_assoc _ _ (front l D),(h D).eq,
    Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (Locality.turn (back n B) t),
    (h _).eq,Matrix.mul_assoc _ (Locality.turn (back n B) t),hinv,mul_one,evolve,hmul,hmul,Matrix.mul_assoc]

end Quench.Potts.Spatial.Slab
end
