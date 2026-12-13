module

public import Squeezing.WaveQuantumHPResidual

@[expose] public section

/-!
# Exact, harmonic and restricted bond Hamiltonians
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open scoped InnerProductSpace ENNReal
open Complex (I)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} {e : HilbertBasis (Config ι) ℂ E}
variable {A B : Observable ι ℂ} {X Y : E →L[ℂ] E} {K : ℝ}

namespace HP
variable {i j : ι} {α β : ℕ → ℕ} {f g : ℕ → ℝ} {M : ℕ}

variable {u v : Config ι → ℂ} {a b L R : ℝ} {k r : ℕ}

variable {l : ι} {w : Config ι → ℝ} {c d : ℝ}

variable {J U : ℝ}

def occupation (i : ι) := onSite i number

def firstOrder (M : ℕ) (i j : ι) :=
  (size M:ℂ) • (1 : Observable ι ℂ)-occupation i-occupation j

def quadratic (M : ℕ) (i j : ι) (J U : ℝ) :=
  Complex.ofReal (-J/2) • (firstOrder M i j+freeField i false*freeField j false) +
  Complex.ofReal (-U/2) • (freeField i true*freeField j true)

def auxiliary (M : ℕ) (R : ℝ) (r : ℕ) (i j : ι) (J U : ℝ) :=
  quadratic M i j J U+restricted i j R r (raw M i j J U)

def xxzBond {T : Type*} [Ring T] [Algebra ℂ T] (s : ℝ) (S : Spins ι T)
    (i j : ι) (J U : ℝ) :=
  Complex.ofReal (-J/2) • ((s:ℂ) • (S i .x*S j .x) + (s:ℂ) • (S i .y*S j .y)) +
  Complex.ofReal (-U/2) • ((s:ℂ) • (S i .z*S j .z))

theorem occupation_apply (i : ι) (v : Config ι → ℂ) (m : Config ι) :
    occupation i v m = (m i:ℂ)*v m := by
  rw [occupation,onSite_apply,number_apply,strand_at,smul_eq_mul]

theorem remainder_formula (M : ℕ) (i j : ι) :
    mult (remainder M i j) = (size M:ℂ) • (matrix M i .x*matrix M j .x)-firstOrder M i j := by
  apply LinearMap.ext
  intro v
  funext m
  rw [mult_apply,axial_matrix,axial_matrix,firstOrder]
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,mul_apply_eq_comp,mult_apply,occupation_apply,one_apply_eq_self,remainder,
    Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_mul]
  ring

theorem cross_formula (hm : 0 < M) (i j : ι) (a : Bool) :
    cross M i j a =
      (size M:ℂ) • (matrix M i (axis a)*matrix M j (axis a))-freeField i a*freeField j a := by
  rw [cross,actual_formula hm,actual_formula hm,smul_mul_assoc,mul_smul_comm,smul_smul,
    ←Complex.ofReal_mul,←sq,Real.sq_sqrt (size_pos hm).le]

theorem raw_formula (hm : 0 < M) (i j : ι) (J U : ℝ) :
    raw M i j J U = xxzBond (size M) (matrix M) i j J U-quadratic M i j J U := by
  rw [raw,remainder_formula,cross_formula hm,cross_formula hm,quadratic,xxzBond]
  simp only [axis,Bool.false_eq_true,↓reduceIte,smul_add,smul_sub]
  abel

theorem auxiliary_formula (hm : 0 < M) (R : ℝ) (r : ℕ) (i j : ι) (J U : ℝ) :
    auxiliary M R r i j J U = xxzBond (size M) (matrix M) i j J U-
      residual i j R r (raw M i j J U) := by
  rw [auxiliary,residual,raw_formula hm]
  abel

variable {S : Spins ι (E →L[ℂ] E)}

theorem Representation.bond (h : Representation M e S) (i j : ι) (J U : ℝ) :
    Realizes e (xxzBond (size M) (matrix M) i j J U) (xxzBond (size M) S i j J U) :=
  ((((h i .x).mul (h j .x)).smul _).add (((h i .y).mul (h j .y)).smul _)).smul _ |>.add
    ((((h i .z).mul (h j .z)).smul _).smul _)

end HP
end Spin
end Squeezing.WaveQuantum
