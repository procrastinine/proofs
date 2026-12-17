import Kpz.ThermalCurrent.VertexQuadraticFactors

/-!
# The coefficient of each raising operator

The value of the quartic at the extreme eigenvalue of a level fixes
the weight of the adjacent transition. It vanishes at the cutoff and
is strictly positive on every interior link.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.ThermalRegister.Casimir
open Reduction PairSpectrum

namespace ShortRoot

variable {Z Z' Z'' : Stage G} {B : Rep G (Fin N)} {t : Matrix (Fin N) Unit ℂ}

open Quadratic

structure Ladder (V : Rep G (Fin d)) (h : ℝ) extends Tower V h where
  positive : 0 < V.cT
  link : ∀ j, Modes.Factors (modes j) (modes (j+1)) (step j)

def Tower.ladder [NeZero d] (T : Tower V h) (hp : 0 < V.cT) :
    Ladder V h := by
  refine ⟨T,hp,fun j => Classical.choice ?_⟩
  exact Modes.factors (T.modes j) (T.modes (j+1)) (T.step j) hp T.pos
    (T.size j) (T.size (j+1))

def quartic (s : ℕ) (h u : ℝ) : ℝ :=
  ((width s h)^2 - u^2) * (u^2 - (h/6)^2) / 4

def quarticMatrix (s : ℕ) (h : ℝ) (X : Mat α) : Mat α :=
  (1/4:ℂ) • ((((width s h:ℂ)^2) • 1 - X^2) * (X^2 - (((h/6:ℝ):ℂ)^2) • 1))

lemma quartic_apply {β : Type} (s : ℕ) (h : ℝ)
    {X : Mat α} {Z : Matrix α β ℂ} {u : ℝ} (he : X * Z = (u:ℂ) • Z) :
    quarticMatrix s h X * Z = (quartic s h u:ℂ) • Z := by
  simp only [quarticMatrix,quartic,sq,Matrix.smul_mul,Matrix.mul_assoc,
    Matrix.sub_mul,Matrix.one_mul,he,Matrix.mul_sub,Matrix.mul_smul]
  push_cast
  module

lemma quartic_blocks {β : Type} [Fintype β] [DecidableEq β] (s : ℕ) (h : ℝ)
    {X : Mat α} {Z : Matrix α β ℂ} {Y : Mat β} (he : X * Z = Z * Y) :
    quarticMatrix s h X * Z = Z * quarticMatrix s h Y := by
  have hh : X^2 * Z = Z * Y^2 := by
    rw [sq,Matrix.mul_assoc,he,← Matrix.mul_assoc,he,Matrix.mul_assoc,sq]
  have h₁ (u : ℂ) : (u • 1 - X^2) * Z = Z * (u • 1 - Y^2) := by
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,hh,
      Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one]
  have h₂ (u : ℂ) : (X^2 - u • 1) * Z = Z * (Y^2 - u • 1) := by
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,hh,
      Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one]
  rw [quarticMatrix,quarticMatrix,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,
    h₂,← Matrix.mul_assoc,h₁,Matrix.mul_assoc]

namespace Ladder

variable (T : Ladder V h)

abbrev base (j : ℕ) := Fin (T.level j).n
abbrev A (j : ℕ) := (T.level j).A
abbrev W (j : ℕ) := (T.modes j).spin
abbrev block (j : ℕ) (i : (T.modes j).F) := (T.modes j).P.P i
abbrev E (j : ℕ) := (T.step j).E
abbrev origin (j : ℕ) := T.block j (T.link j).i
abbrev target (j : ℕ) := T.block (j+1) (T.link j).j

def η (s j : ℕ) : ℝ :=
  Real.sqrt (quartic s h (width j h) / (T.link j).weight)

def arrow (s j : ℕ) (a : Fin N) := (T.η s j:ℂ) • T.E j a
def F (s j : ℕ) := (T.η s j:ℂ) • (T.step j).contracted V

lemma weight_pos (j : ℕ) : 0 < (T.link j).weight :=
  T.positive.trans_le (T.link j).lower

include T in
lemma quartic_pos {s j : ℕ} (hj : j < s) : 0 < quartic s h (width j h) := by
  have hp := T.pos
  have ha : width j h < width s h := by
    unfold width
    exact add_lt_add_left (by exact_mod_cast hj) _
  have hb : h/6 < width j h := by unfold width; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hc : 0 ≤ h/6 := by linarith
  exact div_pos (mul_pos (sub_pos.mpr (by nlinarith)) (sub_pos.mpr (by nlinarith)))
    (by norm_num)

lemma η_pos {s j : ℕ} (hj : j < s) : 0 < T.η s j :=
  Real.sqrt_pos.mpr (div_pos (T.quartic_pos hj) (T.weight_pos j))

lemma η_last (s : ℕ) : T.η s s = 0 := by simp [η,quartic]

lemma η_sq {s j : ℕ} (hj : j ≤ s) :
    (T.η s j)^2 * (T.link j).weight = quartic s h (width j h) := by
  rcases hj.eq_or_lt with rfl|hj
  · simp [T.η_last,quartic]
  rw [η,Real.sq_sqrt (div_pos (T.quartic_pos hj) (T.weight_pos j)).le,
    div_mul_cancel₀ _ (T.weight_pos j).ne']

lemma F_last (s : ℕ) : T.F s s = 0 := by simp [F,T.η_last]

lemma F_src (s j : ℕ) : T.F s j * T.origin j = T.F s j := by
  rw [F,origin,block,Matrix.smul_mul,(T.link j).src]

lemma F_dst (s j : ℕ) : T.target j * T.F s j = T.F s j := by
  rw [F,target,block,Matrix.mul_smul,(T.link j).dst]

lemma F_from {s j : ℕ} (hj : j ≤ s) :
    (T.F s j)ᴴ * T.F s j = (quartic s h (width j h):ℂ) • T.origin j := by
  rw [F,origin,block,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,(T.link j).from_eq,smul_smul,smul_smul,
    ← sq,← Complex.ofReal_pow,← Complex.ofReal_mul,T.η_sq hj]

lemma F_to {s j : ℕ} (hj : j ≤ s) :
    T.F s j * (T.F s j)ᴴ = (quartic s h (width j h):ℂ) • T.target j := by
  rw [F,target,block,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,(T.link j).to_eq,smul_smul,smul_smul,
    ← sq,← Complex.ofReal_pow,← Complex.ofReal_mul,T.η_sq hj]

end Ladder
end ShortRoot
end Kpz.ThermalCurrent
