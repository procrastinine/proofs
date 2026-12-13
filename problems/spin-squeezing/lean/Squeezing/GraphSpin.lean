module

public import Squeezing.PolarizedCasimir
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Eigenspace.Basic

@[expose] public section

/-!
# Orthogonal projections by total spin deficit

For N qubits the maximum total spin is N/2. The sector with deficit
l has spin N/2 − l. Its projector is defined intrinsically by the
collective Casimir, with zero assigned to indices above N/2.
-/

noncomputable section
namespace Squeezing.GraphSpin
open ChainOperators Exchange HybridCasimir
open scoped InnerProductSpace

def spin (N l : ℕ) : ℝ := (N:ℝ)/2-l

def value (N l : ℕ) : ℝ := spin N l*(spin N l+1)

def sector (N l : ℕ) : Submodule ℂ (Space N) :=
  Module.End.eigenspace (casimir N).toLinearMap (value N l:ℂ)

def P (N l : ℕ) : Op N :=
  if 2*l ≤ N then (sector N l).starProjection else 0

variable {N l k : ℕ}

theorem spin_nonneg (h : 2*l ≤ N) : 0 ≤ spin N l := by
  have ht : 2*(l:ℝ) ≤ N := by exact_mod_cast h
  unfold spin
  linarith

theorem value_inj (hl : 2*l ≤ N) (hk : 2*k ≤ N) (he : value N l = value N k) : l = k := by
  have h₁ := spin_nonneg hl
  have h₂ := spin_nonneg hk
  have h : (spin N l-spin N k)*(spin N l+spin N k+1) = 0 := by
    unfold value at he
    nlinarith
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by linarith))
  unfold spin at eq
  exact_mod_cast (show (l:ℝ) = k by linarith)

theorem mem_sector {x : Space N} :
    x ∈ sector N l ↔ casimir N x = (value N l:ℂ) • x :=
  Module.End.mem_eigenspace_iff

theorem P_zero (h : N < 2*l) : P N l = 0 := by rw [P,ite_eq_right (not_le.mpr h)]

theorem P_hermitian (N l : ℕ) (v w : Space N) : ⟪P N l v,w⟫_ℂ = ⟪v,P N l w⟫_ℂ := by
  rw [P]
  split
  · exact Submodule.inner_starProjection_left_eq_right _ _ _
  simp

theorem P_norm (N l : ℕ) (v : Space N) : ‖P N l v‖ ≤ ‖v‖ := by
  rw [P]
  split
  · exact Submodule.norm_starProjection_apply_le _ _
  simp

theorem P_fixes (h : 2*l ≤ N) {x : Space N} (hx : casimir N x = (value N l:ℂ) • x) :
    P N l x = x := by
  rw [P,ite_eq_left h]
  exact Submodule.starProjection_eq_self_iff.mpr (mem_sector.mpr hx)

theorem P_level (N l : ℕ) (x : Space N) :
    casimir N (P N l x) = (value N l:ℂ) • P N l x := by
  rw [P]
  split
  · exact mem_sector.mp (Submodule.starProjection_apply_mem _ _)
  simp

theorem casimir_P (N l : ℕ) :
    casimir N * P N l = (value N l:ℂ) • P N l :=
  ContinuousLinearMap.ext (P_level N l)

theorem P_idem (N l : ℕ) : P N l * P N l = P N l := by
  by_cases h : 2*l ≤ N
  · exact ContinuousLinearMap.ext fun x => P_fixes h (P_level N l x)
  rw [P_zero (not_le.mp h),mul_zero]

theorem inner_zero {v w : Space N} {a b : ℝ} (hv : casimir N v = (a:ℂ) • v)
    (hw : casimir N w = (b:ℂ) • w) (hab : a ≠ b) : ⟪v,w⟫_ℂ = 0 := by
  have he := casimir_hermitian N v w
  rw [hv,hw,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at he
  exact (mul_eq_zero.mp (show ((a:ℂ)-b)*⟪v,w⟫_ℂ = 0 by rw [sub_mul,he,sub_self])).resolve_left
    (sub_ne_zero.mpr (by exact_mod_cast hab))

theorem P_kills {v : Space N} {a : ℝ} (hv : casimir N v = (a:ℂ) • v)
    (ha : value N l ≠ a) : P N l v = 0 := by
  apply ext_inner_left ℂ
  intro w
  rw [←P_hermitian,inner_zero (P_level N l w) hv ha,inner_zero_right]

theorem P_mul (h : l ≠ k) : P N l * P N k = 0 := by
  by_cases hl : 2*l ≤ N
  · by_cases hk : 2*k ≤ N
    · exact ContinuousLinearMap.ext fun x => P_kills (P_level N k x)
        (fun hv => h (value_inj hl hk hv))
    rw [P_zero (not_le.mp hk),mul_zero]
  rw [P_zero (not_le.mp hl),zero_mul]

theorem P_plusX (N : ℕ) : P N 0 (plusX N) = plusX N := by
  apply P_fixes (by simp)
  rw [casimir_plusX,show value N 0 = (N:ℝ)*(N+2)/4 by simp [value,spin]; ring]

end Squeezing.GraphSpin
