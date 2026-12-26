import Kpz.Ballistic.Channel
import Kpz.Ballistic.First

/-!
# Extensive observables obtained by carrying a register through a chain

Consider an additive observable of a pass. Splitting the interval after
a prefix gives the observable on the prefix plus the observable on
the rest, conjugated through the prefix. An endpoint difference has
this property too. This allows for the Poisson correction without
changing the bulk observable.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]

open Kpz.Rows.Finite
variable {R : Gate α d} {D : ∀ n, Joint α d n}

def Additive (R : Gate α d) (D : ∀ n, Joint α d n) : Prop :=
  D 0 = 0 ∧ ∀ n m, D (n+m) = pad (n+m) 0 (D n) + extendLeft R (n+m) n (D m)

omit [Nonempty α] in
lemma pad_le {o : ℕ} (h : o + m ≤ n) (A : Joint α d m) :
    ‖pad n o A‖ ≤ ‖A‖ := by
  let F : Joint α d m →⋆ₐ[ℂ] Joint α d n :=
    { pad n o with
      map_zero' := map_zero (pad n o)
      map_star' := fun Y => pad_star Y
      map_one' := pad_one
      map_mul' := fun X Y => pad_mul X Y h
      commutes' := fun z => by
        change pad n o (algebraMap ℂ (Joint α d m) z) = _
        rw [Algebra.algebraMap_eq_smul_one,map_smul,pad_one,Algebra.algebraMap_eq_smul_one] }
  exact NonUnitalStarAlgHom.norm_apply_le F A

omit [Nonempty α] in
lemma extend_star (R : Gate α d) (X : Joint α d m) (n j : ℕ) :
    extendLeft R n j Xᴴ = (extendLeft R n j X)ᴴ := by
  simp only [extendLeft_eq,pad_star,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc]

omit [Nonempty α] in
lemma extend_mul (R : Gate α d) (X Y : Joint α d m) {j : ℕ} (hj : j+m ≤ n) :
    extendLeft R n j (X*Y) = extendLeft R n j X * extendLeft R n j Y := by
  simp only [extendLeft_eq,pad_mul _ _ hj,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (R.Uk j) (R.Uk j)ᴴ,(R.Uk_unitary j).2,one_mul]

lemma extend_le (R : Gate α d) (X : Joint α d m) {j : ℕ} (hj : j+m ≤ n) :
    ‖extendLeft R n j X‖ ≤ ‖X‖ := by
  rw [extendLeft_eq]
  refine (norm_mul_le ..).trans ?_
  rw [norm_unitary (R.Uk_unitary j).1,mul_one]
  refine (norm_mul_le ..).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose,norm_unitary (R.Uk_unitary j).1,one_mul]
  exact pad_le hj X

lemma Additive.linear (h : Additive R D) (n : ℕ) : ‖D n‖ ≤ n * ‖D 1‖ := by
  induction n with
  | zero => simp [h.1]
  | succ n ih =>
    rw [h.2 n 1,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add ((pad_le (by omega) _).trans ih)
      (extend_le _ _ le_rfl))

def corrected (R : Gate α d) (D : ∀ n, Joint α d n) (z : ℂ) (Y : Matrix α α ℂ)
    (n : ℕ) : Joint α d n :=
  D n - (n:ℂ) • z • 1 + (registerSweep R Y n - auxHom α _ Y)

lemma extend_register (R : Gate α d) (Y : Matrix α α ℂ) (n m : ℕ) :
    extendLeft R (n+m) n (registerSweep R Y m) = registerSweep R Y (n+m) := by
  rw [registerSweep,registerSweep,extendLeft_full R _ le_rfl,pad_aux,R.Uk_eq_Ug]

lemma extend_aux (R : Gate α d) (Y : Matrix α α ℂ) (n m : ℕ) :
    extendLeft R (n+m) n (auxHom α (Cfg d m) Y) = pad (n+m) 0 (registerSweep R Y n) := by
  rw [extendLeft_eq,pad_aux,registerSweep,pad_mul _ _ (by omega),pad_mul _ _ (by omega),
    pad_star,pad_prefix R (by omega),pad_aux]

lemma Additive.correct (h : Additive R D) (z : ℂ) (Y : Matrix α α ℂ) :
    Additive R (corrected R D z Y) := by
  constructor
  · have hu : R.Ug (r:=0) = 1 := rfl
    simp [corrected,h.1,registerSweep,hu]
  intro n m
  have he : extendLeft R (n+m) n (1 : Joint α d m) = 1 := by
    rw [extendLeft_eq,pad_one,mul_one,(R.Uk_unitary n).1]
  rw [corrected,corrected,corrected,h.2, Nat.cast_add,add_smul]
  simp only [map_add,map_sub,map_smul,pad_one,pad_aux,extend_register,extend_aux,he]
  abel

end Kpz.Ballistic
