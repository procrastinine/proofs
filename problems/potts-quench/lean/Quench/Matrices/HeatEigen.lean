module

public import Quench.Potts.Mesh
public import Quench.Matrices.GramTrace

/-!
# The finite-ring pressure and its lowest energy

A positive ground state bounds each diagonal heat entry. For the
converse bound split time into halves and apply Cauchy–Schwarz to the
same state. Neither argument requires an eigenvalue count.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Heat

open Filter Topology Matrix
variable {I : Type*} [Fintype I]

theorem trace_limit {α : Type*} {l : Filter α} {A : α → Matrix I I ℝ} {B : Matrix I I ℝ}
    (h : Tendsto A l (𝓝 B)) :
    Tendsto (fun n => trace (A n)) l (𝓝 (trace B)) := by
  simp only [Matrix.trace, diag_apply]
  exact tendsto_finsetSum _ fun i _ => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) i

theorem vector_limit {α : Type*} {l : Filter α} {A : α → Matrix I I ℝ} {B : Matrix I I ℝ}
    (h : Tendsto A l (𝓝 B)) (x : I → ℝ) :
    Tendsto (fun n => A n *ᵥ x) l (𝓝 (B *ᵥ x)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact tendsto_finsetSum _ fun j _ =>
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j).mul_const _

theorem trace_ceiling {A : Matrix I I ℝ} (ha : ∀ i j, 0 ≤ A i j)
    {x : I → ℝ} (hx : ∀ i, 0 < x i) {c : ℝ} (he : A *ᵥ x = c • x) :
    trace A ≤ (Fintype.card I : ℝ) * c := by
  have h (i : I) : A i i ≤ c := by
    apply (mul_le_mul_iff_left₀ (hx i)).mp
    have hm := single_le_sum (s := univ) (f := fun j => A i j * x j)
      (fun j _ => mul_nonneg (ha i j) (hx j).le) (mem_univ i)
    exact hm.trans_eq (congrFun he i)
  have ht := sum_le_sum (s := univ) fun i _ => h i
  simpa only [sum_const, card_univ, nsmul_eq_mul, Matrix.trace, diag_apply] using ht

variable [DecidableEq I]

theorem eigen_power {A : Matrix I I ℝ} {x : I → ℝ} {c : ℝ} (he : A *ᵥ x = c • x) (n : ℕ) :
    (A ^ n) *ᵥ x = c ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mulVec_mulVec, he, mulVec_smul, ih, smul_smul, pow_succ']

variable [Nonempty I]

theorem exp_eigen {A : Matrix I I ℝ} {x : I → ℝ} {c : ℝ} (he : A *ᵥ x = c • x) (t : ℝ) :
    NormedSpace.exp (t • A) *ᵥ x = Real.exp (t * c) • x := by
  have hd (i j : I) : HasDerivAt (fun u : ℝ => ((1 : Matrix I I ℝ) + u • A) i j) (A i j) 0 := by
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const (A i j)).const_add
      ((1 : Matrix I I ℝ) i j))
  have h := vector_limit (matrix_limit (g := A) (f := fun u : ℝ => 1 + u • A)
    (by simp) hd t) x
  have hp (n : ℕ) : ((1 : Matrix I I ℝ) + (t / n) • A) *ᵥ x =
      (1 + t * c / n) • x := by
    rw [add_mulVec, one_mulVec, smul_mulVec, he, smul_smul, add_smul, one_smul, div_mul_eq_mul_div]
  exact tendsto_nhds_unique h (((Real.tendsto_one_add_div_pow_exp (t * c)).smul
    (tendsto_const_nhds (x := x))).congr (fun n => (eigen_power (hp n) n).symm))

end Quench.Heat

namespace Quench.Potts.Vacuum

open Matrix

variable {C J : Type*} [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J] [Nonempty C]
  {s : Equiv.Perm J} (Ω : Vacuum s C)

theorem heat_eigen (t : ℝ) : rawHeat s t *ᵥ Ω.x = Real.exp (t * Ω.value (G s)) • Ω.x :=
  Heat.exp_eigen Ω.generator t

theorem trace_upper {t : ℝ} (ht : 0 ≤ t) :
    trace (rawHeat (C := C) s t) ≤
      (Fintype.card (J → C) : ℝ) * Real.exp (t * Ω.value (G s)) :=
  Heat.trace_ceiling (rawHeat_nonneg _ ht) Ω.pos (Ω.heat_eigen t)

theorem trace_lower (t : ℝ) :
    Real.exp (t * Ω.value (G s)) ≤ trace (rawHeat (C := C) s t) := by
  have h := Heat.trace_controls_vector (rawHeat s (t/2)) Ω.x
  rw [rawHeat_symm, ← rawHeat_add, add_halves, Ω.heat_eigen, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Real.exp_add, ← add_mul, add_halves] at h
  exact (mul_le_mul_iff_left₀ Ω.norm_pos).mp h

include Ω in
theorem trace_positive (t : ℝ) : 0 < trace (rawHeat (C := C) s t) :=
  (Real.exp_pos _).trans_le (Ω.trace_lower t)

end Quench.Potts.Vacuum
