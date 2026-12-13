module

public import Quench.Potts.Columns.Marks
public import Quench.Matrices.PottsHeat

/-!
# A spatial transfer for a heat pair at every temperature and angle

Two independent time intervals are subdivided into the same number
of steps. A positive semidefinite column matrix depends on the energy
per site and the two times. It is common to all ring sizes and gives
both marked and unmarked traces of the quantum heat kernel in the limit.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Matrix Filter Topology

variable {C : Type*} [Fintype C] [DecidableEq C] {n N : ℕ}

omit [Fintype C] in
theorem Twist.site_one {K : Type*} [CommSemiring K] (i : Fin n) :
    Twist.site i (fun _ : C => (1 : K)) = 1 := by
  simp [Twist.site]

theorem twoMarks_one {K : Type*} [CommSemiring K] [NeZero n]
    (M : Matrix (Fin n → C) (Fin n → C) K) (i : Fin N) (j : Fin n) :
    twoMarks M (fun _ => 1) (fun _ => 1) i j = trace (M^N) := by
  rw [twoMarks, Twist.site_one, Twist.site_one, one_mul, mul_one,
    ← pow_add, Nat.add_sub_of_le i.isLt.le]

namespace Spatial

abbrev width (k : ℕ) := k+1+(k+1)

def cut (k : ℕ) : Fin (width k) := Fin.natAdd (k+1) 0

def spacing (t u : ℝ) (k : ℕ) : Fin (width k) → ℝ :=
  Fin.append (fun _ : Fin (k+1) => t/(k+1 : ℕ)) (fun _ : Fin (k+1) => u/(k+1 : ℕ))

variable (C : Type*) [Fintype C] [DecidableEq C]

def transfer (e t u : ℝ) (k : ℕ) :=
  Real.exp ((t + u) * (e-2)) • column (C := C) (spacing t u k)

theorem gram {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (e : ℝ) (k : ℕ) :
    Heat.Gram (transfer C e t u k) := by
  have hd (i : Fin (width k)) : 0 ≤ spacing t u k i := by
    unfold spacing
    induction i using Fin.addCases
    · rw [Fin.append_left]; positivity
    rw [Fin.append_right]; positivity
  obtain ⟨L,hl,U,hU⟩ := column_gram (C := C) hd
  refine ⟨L,hl,Real.sqrt (Real.exp ((t+u)*(e-2))) • U,?_⟩
  rw [transfer, hU, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt (Real.exp_pos _).le]

variable {C} [NeZero N]

def marked (e t u : ℝ) (f g : C → ℝ) (j : Fin N) :=
  trace (Twist.site (n := N) 0 f * heat (finRotate N) (N*e) t * Twist.site j g *
    heat (finRotate N) (N*e) u)

theorem scale_turn {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (e : ℝ) (f g : C → ℝ) (j : Fin N) (k : ℕ) :
    twoMarks (transfer C e t u k) f g j (cut k) =
      trace (Twist.site (n := N) 0 f *
        (Real.exp (t * (N*e - 2*Fintype.card (Fin N))) •
          (rectangle (finRotate N) (t / (k+1 : ℕ)) ^ (k+1))) * Twist.site j g *
        (Real.exp (u * (N*e - 2*Fintype.card (Fin N))) •
          (rectangle (finRotate N) (u / (k+1 : ℕ)) ^ (k+1)))) := by
  rw [transfer, twoMarks_smul, spacing, cut,
    ← rectangle_turn_two (div_nonneg ht (Nat.cast_nonneg _)) (div_nonneg hu (Nat.cast_nonneg _))]
  simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Fintype.card_fin,
    ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

variable [Nonempty C]

theorem marked_limit {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (e : ℝ) (f g : C → ℝ) (j : Fin N) :
    Tendsto (fun k => twoMarks (transfer C e t u k) f g j (cut k)) atTop
      (𝓝 (marked e t u f g j)) := by
  simp only [scale_turn ht hu, marked]
  have h₁ := (heat_limit (C := C) (finRotate N) (N*e) t).comp (tendsto_add_atTop_nat 1)
  have h₂ := (heat_limit (C := C) (finRotate N) (N*e) u).comp (tendsto_add_atTop_nat 1)
  exact Heat.trace_limit (((tendsto_const_nhds.mul h₁).mul tendsto_const_nhds).mul h₂)

theorem trace_limit {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (e : ℝ) (N : ℕ) [NeZero N] :
    Tendsto (fun k => trace (transfer C e t u k ^ N)) atTop
      (𝓝 (trace (heat (C := C) (finRotate N) (N*e) (t+u)))) := by
  have h := marked_limit ht hu e (fun _ : C => 1) (fun _ => 1) (0 : Fin N)
  simpa only [twoMarks_one, marked, Twist.site_one, one_mul, mul_one, heat_add] using h

theorem correlation_limit {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (e : ℝ) (f g : C → ℝ) (j : Fin N) :
    Tendsto (fun k => twoMarks (transfer C e t u k) f g j (cut k) /
      trace (transfer C e t u k ^ N)) atTop
      (𝓝 (marked e t u f g j / trace (heat (C := C) (finRotate N) (N*e) (t+u)))) :=
  (marked_limit ht hu e f g j).div (trace_limit ht hu e N) (heat_trace_pos _ _ _).ne'

end Spatial

end Quench.Potts
