module

public import Quench.Matrices.HeatOrder

/-!
# Long imaginary time for a positive finite semigroup

A stationary positive vector gives a rank-one projection. Subtract
a fixed positive multiple of it from the kernel at time one. The
remaining nonnegative matrix scales the same vector by a strict
contraction factor. This bounds the error at all later times.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Perron

open Matrix Filter Topology

variable {X : Type*} [Fintype X] {x : X → ℝ}
  {A B : Matrix X X ℝ}

def projection (x : X → ℝ) : Matrix X X ℝ := (x ⬝ᵥ x)⁻¹ • vecMulVec x x

theorem projection_symm (x : X → ℝ) : (projection x)ᵀ = projection x := by
  rw [projection, transpose_smul, transpose_vecMulVec]

theorem mul_projection {b : ℝ} (h : A *ᵥ x = b • x) :
    A * projection x = b • projection x := by
  rw [projection, Matrix.mul_smul, Matrix.mul_vecMulVec, h, smul_vecMulVec, smul_comm]

theorem projection_mul (h : Aᵀ *ᵥ x = x) : projection x * A = projection x := by
  rw [projection, Matrix.smul_mul, vecMulVec_mul, ← Matrix.mulVec_transpose, h]

theorem projection_trace (x : X → ℝ) (A : Matrix X X ℝ) :
    trace (projection x * A) = (x ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ x) := by
  rw [projection, Matrix.smul_mul, trace_smul, vecMulVec_mul, trace_vecMulVec,
    dotProduct_comm x (x ᵥ* A), ← dotProduct_mulVec, smul_eq_mul, div_eq_inv_mul]

variable [Nonempty X]

theorem norm_positive (hx : ∀ i, 0 < x i) : 0 < x ⬝ᵥ x :=
  sum_pos (fun i _ => mul_pos (hx i) (hx i)) univ_nonempty

theorem projection_positive (hx : ∀ i, 0 < x i) (i j : X) : 0 < projection x i j :=
  mul_pos (inv_pos.mpr (norm_positive hx)) (mul_pos (hx i) (hx j))

theorem trace_one (hx : ∀ i, 0 < x i) : trace (projection x) = 1 := by
  rw [projection, trace_smul, trace_vecMulVec, smul_eq_mul, inv_mul_cancel₀ (norm_positive hx).ne']

theorem projection_fixes (hx : ∀ i, 0 < x i) : projection x *ᵥ x = x := by
  rw [projection, smul_mulVec, vecMulVec_mulVec]
  funext i
  change (x ⬝ᵥ x)⁻¹ * (x i * (x ⬝ᵥ x)) = x i
  rw [mul_left_comm, inv_mul_cancel₀ (norm_positive hx).ne', mul_one]

theorem minorization (hx : ∀ i, 0 < x i) (ha : ∀ i j, 0 < A i j) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ i j, 0 ≤ (A - ε • projection x) i j := by
  let f : X × X → ℝ := fun p => A p.1 p.2 / projection x p.1 p.2
  obtain ⟨z,_,hz⟩ := exists_min_image univ f univ_nonempty
  have hp : 0 < f z := div_pos (ha _ _) (projection_positive hx _ _)
  refine ⟨min (f z) 1, lt_min hp one_pos, min_le_right _ _, fun i j => ?_⟩
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact sub_nonneg.mpr ((le_div_iff₀ (projection_positive hx i j)).mp
    ((min_le_left _ _).trans (hz (i,j) (mem_univ _))))

variable [DecidableEq X]

theorem power_projection (hx : ∀ i, 0 < x i) (h : A *ᵥ x = x) (h' : Aᵀ *ᵥ x = x)
    (ε : ℝ) (n : ℕ) :
    A^n = (A - ε • projection x)^n + (1 - (1-ε)^n) • projection x := by
  let D := A - ε • projection x
  have hd : D *ᵥ x = (1-ε) • x := by
    unfold D
    rw [sub_mulVec, h, smul_mulVec, projection_fixes hx, sub_smul, one_smul]
  induction n with
  | zero => simp
  | succ n ih =>
    have he : D^n * A = D^(n+1) + (ε * (1-ε)^n) • projection x := by
      have ha : A = D + ε • projection x := (sub_add_cancel _ _).symm
      conv_lhs => rw [ha]
      rw [Matrix.mul_add, ← pow_succ, Matrix.mul_smul,
        mul_projection (Heat.eigen_power hd n), smul_smul]
    rw [pow_succ, ih, Matrix.add_mul, Matrix.smul_mul, projection_mul h',
      he, add_assoc, ← add_smul, pow_succ (1-ε)]
    congr 2
    ring

omit [DecidableEq X] [Nonempty X] in
theorem entry_ceiling {b : ℝ} (hx : ∀ i, 0 < x i)
    (ha : ∀ i j, 0 ≤ A i j) (h : A *ᵥ x = b • x) (i j : X) :
    A i j ≤ b * x i / x j := by
  apply (le_div_iff₀ (hx j)).mpr
  exact (single_le_sum (s := univ) (f := fun k => A i k * x k)
    (fun k _ => mul_nonneg (ha i k) (hx k).le) (mem_univ j)).trans_eq (congrFun h i)

theorem sandwich (hx : ∀ i, 0 < x i) (h : A *ᵥ x = x) (h' : Aᵀ *ᵥ x = x)
    (hb : ∀ i j, 0 ≤ B i j) (he : B *ᵥ x = x) (he' : Bᵀ *ᵥ x = x)
    {ε : ℝ} (hD : ∀ i j, 0 ≤ (A - ε • projection x) i j) (n : ℕ) (i j : X) :
    (1-(1-ε)^n) * projection x i j ≤ (A^n * B) i j ∧
    (A^n * B) i j ≤ (1-(1-ε)^n) * projection x i j + (1-ε)^n * x i / x j := by
  let D := A - ε • projection x
  have hd : D *ᵥ x = (1-ε) • x := by
    unfold D
    rw [sub_mulVec, h, smul_mulVec, projection_fixes hx, sub_smul, one_smul]
  have hp (k l : X) : 0 ≤ (D ^ n * B) k l :=
    sum_nonneg fun m _ => mul_nonneg (Matrix.pow_apply_nonneg hD n k m) (hb m l)
  have hs : (D^n * B) *ᵥ x = (1-ε)^n • x := by
    rw [← mulVec_mulVec, he, Heat.eigen_power hd n]
  rw [power_projection hx h h' ε, Matrix.add_mul, Matrix.smul_mul, projection_mul he',
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_comm]
  exact ⟨le_add_of_nonneg_right (hp i j), add_le_add_right (entry_ceiling hx hp hs i j) _⟩

theorem semigroup_limit (U : ℝ → Matrix X X ℝ) (hx : ∀ i, 0 < x i)
    (h₀ : U 0 = 1) (hadd : ∀ u v, U (u+v) = U u * U v)
    (hp : ∀ t, 0 ≤ t → ∀ i j, 0 ≤ U t i j)
    (hpos : ∀ i j, 0 < U 1 i j)
    (he : ∀ t, U t *ᵥ x = x) (he' : ∀ t, (U t)ᵀ *ᵥ x = x) :
    Tendsto U atTop (𝓝 (projection x)) := by
  obtain ⟨ε,hε,hε',hD⟩ := minorization hx hpos
  have hpow (n : ℕ) : U n = U 1 ^ n := by
    induction n with
    | zero => simp [h₀]
    | succ n ih => rw [Nat.cast_succ, hadd, ih, pow_succ]
  have ht : Tendsto (fun t : ℝ => (1-ε)^⌊t⌋₊) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hε')
      (sub_lt_self 1 hε)).comp tendsto_nat_floor_atTop
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have hl := (ht.const_sub 1).mul_const (projection x i j)
  have hu := hl.add ((ht.mul_const (x i)).div_const (x j))
  rw [sub_zero, one_mul] at hl
  rw [sub_zero, one_mul, zero_mul, zero_div, add_zero] at hu
  have hh (t : ℝ) (ht₀ : 0 ≤ t) :
      (1-(1-ε)^⌊t⌋₊) * projection x i j ≤ U t i j ∧
      U t i j ≤ (1-(1-ε)^⌊t⌋₊) * projection x i j + (1-ε)^⌊t⌋₊ * x i / x j := by
    have h := sandwich hx (he 1) (he' 1) (hp _ (sub_nonneg.mpr (Nat.floor_le ht₀)))
      (he _) (he' _) hD ⌊t⌋₊ i j
    rwa [← hpow, ← hadd, add_sub_cancel] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    ((eventually_ge_atTop 0).mono fun t h => (hh t h).1)
    ((eventually_ge_atTop 0).mono fun t h => (hh t h).2)

end Quench.Perron
