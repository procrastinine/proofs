import Gacs.QubitFrame
import Gacs.SiteCircuit

/-!
# Damped Pauli coordinates and insertions at specified spins

Each undisturbed step multiplies the nonidentity output coordinates
by a local factor in the unit interval. A selected insertion reads
a different coordinate at each spin in its support, with multiplier
of absolute value at most one. The coefficient of the whole insertion
can have either sign.
-/

open Finset
noncomputable section
namespace Gacs.Critical
open LocalWeights

variable {X : Type*} [Fintype X] [DecidableEq X]

abbrev ArrayTable (X : Type*) := (X → Pair) → ℝ

/-- A possibly partial signed change of the output coordinate.
A zero multiplier permits an arbitrary source index. -/
structure Drive (P : Footprints ℕ X) where
  r : ℕ → X → ℝ
  nn : ∀ i x, 0 ≤ r i x
  le : ∀ i x, r i x ≤ 1
  src : ℕ → X → Spin → Spin
  mult : ℕ → X → Spin → ℝ
  bound : ∀ i x a, |mult i x a| ≤ 1
  inside : ∀ i x, x ∈ P.F i → ∀ a, src i x a = a → mult i x a = 0
  outside : ∀ i x, x ∉ P.F i → ∀ a, src i x a = a ∧ mult i x a = 1

namespace Drive

variable {P : Footprints ℕ X} (D : Drive P) (a : ℕ → ℝ)

def gain (n : ℕ) (x : X) := ∏ i ∈ range n, D.r i x

def route (i : ℕ) (x : X) (b : Pair) : Pair := (D.src i x b.1,b.2)

def factor (i : ℕ) (x : X) (b : Pair) : ℝ :=
  D.mult i x b.1 * shrink (D.r i x) (D.src i x b.1)

def step (i : ℕ) : ArrayTable X →ₗ[ℝ] ArrayTable X where
  toFun w b := (∏ x, shrink (D.r i x) (b x).1) * w b +
    a i * ((∏ x, D.factor i x (b x)) * w (fun x => D.route i x (b x)))
  map_add' u v := by ext b; simp; ring
  map_smul' c u := by ext b; simp; ring

omit [Fintype X] in
theorem abs_shrink (i : ℕ) (x : X) (b : Spin) : |shrink (D.r i x) b| ≤ 1 := by
  cases b <;> simp [shrink, abs_of_nonneg (D.nn i x),D.le]

omit [Fintype X] in
theorem factor_bound (i : ℕ) (x : X) (b : Pair) : |D.factor i x b| ≤ 1 := by
  rw [factor,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (D.bound i x _)).trans (D.abs_shrink i x _)

def circuit : ArrayCircuit P a Table (ArrayTable X) where
  pack v b := ∏ x, v x (b x)
  initial _ := depol 1
  step := D.step a
  ideal i x v b := shrink (D.r i x) b.1 * v b
  change i x v b := D.factor i x b * v (D.route i x b)
  rule := by
    intro i v
    ext b
    simp [step,prod_mul_distrib]
  outside := by
    intro i x hx
    ext v b
    simp [route,factor,(D.outside i x hx _).1,(D.outside i x hx _).2]
  size v := ‖v‖
  K := 1
  initial_size _ := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr ?_
    rintro ⟨_|i,j⟩ <;> simp [depol,shrink] <;> split <;> simp
  ideal_size i x v := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun b => ?_
    rw [norm_mul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (D.abs_shrink i x _)).trans
      (norm_le_pi_norm v _)
  change_size i x v := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun b => ?_
    rw [norm_mul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (D.factor_bound i x _)).trans
      (norm_le_pi_norm v _)

theorem ideal (x : X) (n : ℕ) : (D.circuit a).line x ∅ n = depol (D.gain n x) := by
  induction n with
  | zero => simp [ArrayCircuit.line,circuit,gain]
  | succ i ih =>
    rw [ArrayCircuit.line, ite_eq_right (notMem_empty _),ih]
    ext b
    change shrink (D.r i x) b.1 * depol (D.gain i x) b = _
    obtain ⟨_|p,q⟩ := b <;> simp [gain,prod_range_succ,depol,shrink]
    split <;> ring

/-- One change of a Pauli component has zero diagonal on a qubit line. -/
theorem singleton (x : X) (i n : ℕ) (hi : i < n) (hx : x ∈ P.F i) (b : Spin) :
    (D.circuit a).line x {i} n (b,b) = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [ArrayCircuit.line]
    by_cases he : n = i
    · subst n
      rw [ite_eq_left (mem_singleton_self _)]
      have hl := (D.circuit a).late x ∅ i i le_rfl
      rw [show insert i ∅ = ({i} : Finset ℕ) from rfl] at hl
      rw [hl,D.ideal]
      change D.factor i x (b,b) * depol (D.gain i x) (D.route i x (b,b)) = 0
      by_cases h : D.src i x b = b
      · simp [factor, D.inside i x hx b h]
      · simp [route,depol,h]
    · rw [ite_eq_right (mt mem_singleton.mp he)]
      change shrink (D.r n x) b * (D.circuit a).line x {i} n (b,b) = 0
      rw [ih (by omega),mul_zero]

end Drive
end Gacs.Critical
