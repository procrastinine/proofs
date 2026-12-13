module

public import Mbl.Heisenberg.Trees.Basic

/-!
# Repeated commutators at one rotation

Each run of h commutators at the same principal interval has coefficient
1/h! for a term that is kept, and h/(h+1)! for an off-diagonal term
being eliminated. The second coefficient includes the change of the
diagonal Hamiltonian. Recording the ratio of successive coefficients
at each attachment makes the scalar associated to a tree independent
of the stage at which one evaluates it.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Tree

open Finset

variable {b : Grid} {X Y : Tree b} {I : Span}

/-- The off-diagonal part assigned to a particular interval. -/
def Target (I : Span) (T : Tree b) := T.span = I ∧ (active b T.shift).Nonempty

instance (I : Span) (T : Tree b) : Decidable (Target I T) := by unfold Target; infer_instance

/-- Length of the current run at I. -/
def run (I : Span) : Tree b → ℕ
  | comm X Y _ => if X.principal = I then run I Y + 1 else 0
  | _ => 0

/-- Input on which this run of commutators acts. -/
def seed (I : Span) : Tree b → Tree b
  | comm X Y o => if X.principal = I then seed I Y else comm X Y o
  | T => T

lemma run_eq_zero (h : Y.step ≠ I) : run I Y = 0 := by
  cases Y <;> simp_all only [run,step,ite_false]

lemma seed_eq_self (h : Y.step ≠ I) : seed I Y = Y := by
  cases Y <;> simp_all only [seed,step,ite_false]

lemma run_comm (h : X.principal = I) (o : Bool) :
    run I (comm X Y o) = run I Y + 1 := by simp [run,h]

lemma seed_comm (h : X.principal = I) (o : Bool) :
    seed I (comm X Y o) = seed I Y := by simp [seed,h]

/-- Flag true denotes a term removed at this rotation. -/
def ratio : Bool → ℕ → ℝ
  | false, n => ((n:ℝ)+1)⁻¹
  | true, 0 => 1/2
  | true, n+1 => ((n:ℝ)+2)/(((n:ℝ)+1)*((n:ℝ)+3))

lemma ratio_bounds (f : Bool) (n : ℕ) : 0 ≤ ratio f n ∧ ratio f n ≤ 1 := by
  cases f
  · rw [ratio]
    exact ⟨by positivity,inv_le_one_of_one_le₀ (by simp)⟩
  cases n
  · norm_num [ratio]
  rw [ratio]
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩

def factor (X Y : Tree b) :=
  ratio (decide (Target X.principal (seed X.principal Y))) (run X.principal Y)

lemma factor_norm (X Y : Tree b) : |factor X Y| ≤ 1 := by
  unfold factor
  rw [abs_of_nonneg (ratio_bounds _ _).1]
  exact (ratio_bounds _ _).2

def coeff (f : Bool) (n : ℕ) : ℝ :=
  if f then (n:ℝ)/((n+1).factorial:ℝ) else ((n.factorial:ℝ))⁻¹

lemma coeff_succ (f : Bool) (n : ℕ) :
    coeff f (n+1) = ratio f n * (if n = 0 then 1 else coeff f n) := by
  cases f
  · have h : (if n = 0 then 1 else coeff false n) = ((n.factorial:ℝ))⁻¹ := by
      by_cases hz : n = 0 <;> simp [hz,coeff]
    rw [h,coeff,ratio]
    simp [Nat.factorial_succ,mul_comm]
  cases n with
  | zero => norm_num [coeff,ratio,Nat.factorial]
  | succ n =>
    have hn : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
    simp [coeff,ratio,Nat.factorial_succ]
    field_simp
    ring

end Mbl.Heisenberg.Rotation.Tree
