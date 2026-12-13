module

public import Squeezing.WaveQuantumHPRelations
public import Squeezing.WaveQuantumSpinRotation

@[expose] public section

/-!
# The extended spin algebra for all positive integer and half-integer spins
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

def cartesian {T : Type*} [Ring T] [Algebra ℂ T] (D P Q : T) : Axis → T
  | .x => D
  | .y => P+Q
  | .z => (-I) • (P-Q)

def normalized {T : Type*} [Ring T] [Algebra ℂ T] (M : ℕ) (D P Q : T) (a : Axis) :=
  (M:ℂ)⁻¹ • cartesian D P Q a

def matrix (M : ℕ) (i : ι) (a : Axis) : Observable ι ℂ :=
  normalized M (axial M i) (plus M i) (minus M i) a

section
variable {T : Type*} [Ring T] [Algebra ℂ T] {D P Q : T}

theorem cartesian_comm (hd : bracket P Q = D)
    (hp : bracket D P = (2:ℂ) • P) (hq : bracket D Q = (-2:ℂ) • Q) (a : Axis) :
    bracket (cartesian D P Q (first a)) (cartesian D P Q (second a)) =
      (2*I) • cartesian D P Q a := by
  have hn : bracket (P+Q) (P-Q) = -(D+D) := by
    rw [←hd]
    simp only [bracket,add_mul,mul_add,sub_mul,mul_sub]
    abel
  have hm : bracket (P-Q) D = -((2:ℂ) • (P+Q)) := by
    rw [smul_add,neg_add,←hp,←neg_smul,←hq]
    simp only [bracket,sub_mul,mul_sub]
    abel
  have hl : bracket D (P+Q) = (2:ℂ) • (P-Q) := by
    rw [smul_sub,sub_eq_add_neg,←hp,←neg_smul,←hq]
    simp only [bracket,mul_add,add_mul]
    abel
  cases a
  · have hb : bracket (P+Q) ((-I) • (P-Q)) = (-I) • bracket (P+Q) (P-Q) := by
      rw [bracket,bracket,mul_smul_comm,smul_mul_assoc,smul_sub]
    rw [first,second,cartesian,cartesian,cartesian,hb,hn,neg_smul,smul_neg,neg_neg,
      ←two_smul ℂ D,smul_smul,mul_comm]
  · rw [first,second,cartesian,cartesian,cartesian,bracket_linear,hm,neg_smul,smul_neg,
      neg_neg,smul_smul,mul_comm]
  rw [first,second,cartesian,cartesian,cartesian,hl,smul_smul,mul_neg,mul_assoc,
    Complex.I_mul_I,mul_neg_one,neg_neg]

theorem normalized_comm (hd : bracket P Q = D)
    (hp : bracket D P = (2:ℂ) • P) (hq : bracket D Q = (-2:ℂ) • Q) (M : ℕ) (a : Axis) :
    bracket (normalized M D P Q (first a)) (normalized M D P Q (second a)) =
      (I/Complex.ofReal ((M:ℝ)/2)) • normalized M D P Q a := by
  have he (U V : T) (z : ℂ) : bracket U (z • V) = z • bracket U V := by
    rw [bracket,bracket,mul_smul_comm,smul_mul_assoc,smul_sub]
  rw [normalized,normalized,normalized,bracket_linear,he,cartesian_comm hd hp hq,
    smul_smul,smul_smul,smul_smul,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat]
  congr 1
  rw [div_div_eq_mul_div,div_eq_mul_inv]
  ring

theorem normalized_other {U : T} (hd : Commute D U) (hp : Commute P U) (hq : Commute Q U)
    (M : ℕ) (a : Axis) : Commute (normalized M D P Q a) U := by
  apply Commute.smul_left
  cases a
  · exact hd
  · exact hp.add_left hq
  exact (hp.sub_left hq).smul_left _

end

theorem matrix_triple (h : 0 < M) : Triple ((M:ℝ)/2) (matrix (ι:=ι) M) := by
  refine ⟨by positivity,fun i => normalized_comm (ladder_comm M i)
    (axial_plus M i) (axial_minus M i) M,?_⟩
  intro i j hij a b
  apply sub_eq_zero.mpr
  change Commute (matrix M i a) (matrix M j b)
  apply normalized_other
  all_goals
    apply Commute.symm
    apply normalized_other
    all_goals exact shift_other (Ne.symm hij) _ _ _ _

theorem realized_triple (h : 0 < M) {S : Spins ι (E →L[ℂ] E)}
    (hr : ∀ i a, Realizes e (matrix M i a) (S i a)) : Triple ((M:ℝ)/2) S := by
  have hh := matrix_triple (ι:=ι) h
  refine ⟨hh.positive,?_,?_⟩
  · intro i a
    have hc := (hr i (first a)).bracket (hr i (second a))
    rw [hh.local_comm] at hc
    exact hc.unique ((hr i a).smul _)
  intro i j hij a b
  have hc := (hr i a).bracket (hr j b)
  rw [hh.separate _ _ hij] at hc
  exact hc.unique (by intro v; funext m; simp [coeff])

end HP
end Spin
end Squeezing.WaveQuantum
