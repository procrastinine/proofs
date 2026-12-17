import Kpz.ThermalPressure.ScaleSquare
import Kpz.ThermalCells.FlowComparison

/-!
# Metric change preserves every local coefficient in physical units
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.RootConstruction.Rescale

variable {N d L n m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {J : Type} [Fintype J] {t : ℝ} (ht : t ≠ 0) (Q : RationalSquare V)

open Kpz.Rows Kpz.Rows.Finite Kpz.ThermalHierarchy Kpz.Yangian.Periodic Kpz.Yangian.Cells
open scoped Matrix.Norms.Operator ContDiff

def scales (ht : t ≠ 0) : Flows →ₗ[ℝ] Flows where
  toFun c := {
    support := c.support
    toFun i := (t^2)^(i+1) * c i
    mem_support_toFun i := by
      rw [Finsupp.mem_support_iff]
      exact (mul_ne_zero_iff_left (pow_ne_zero _ (pow_ne_zero 2 ht))).symm }
  map_add' c e := by
    ext i
    change _ * (c i + e i) = _ * c i + _ * e i
    rw [mul_add]
  map_smul' u c := by
    ext i
    exact mul_left_comm _ _ _

lemma scales_apply (c : Flows) (j : ℕ) : scales ht c j = (t^2)^(j+1) * c j := rfl

lemma scales_width (c : Flows) : width (scales ht c) = width c := rfl

lemma scaled_rate (u : ℝ) :
    deriv (forward ht Q).R u = (t^2)⁻¹ • deriv Q.R ((t^2)⁻¹ * u) := by
  have h := congrFun (iteratedDeriv_comp_const_smul
    (contDiff_infty.mp Q.smooth_R 1) (t^2)⁻¹) u
  rw [iteratedDeriv_one,iteratedDeriv_one,pow_one] at h
  exact h

variable [NeZero L]

lemma scaled_moved (i : Fin L) (n : ℕ) (u : ℝ) :
    (forward ht Q).moved i n u = (t^2)⁻¹ • Q.moved i n ((t^2)⁻¹*u) := by
  induction n with
  | zero =>
    rw [RationalSquare.moved_zero,RationalSquare.moved_zero,scaled_rate,forward_gate,
      ← Complex.coe_smul,← Complex.coe_smul,smul_mul_assoc,map_smul]
  | succ n ih =>
    rw [RationalSquare.moved_succ,RationalSquare.moved_succ,ih,
      Matrix.mul_smul,Matrix.smul_mul]
    rfl

lemma scaled_density (i : Fin L) (n : ℕ) (u : ℝ) :
    (forward ht Q).density i n u = (t^2)⁻¹ • Q.density i n ((t^2)⁻¹*u) := by
  rw [RationalSquare.density,RationalSquare.density,scaled_moved,← Complex.coe_smul,
    ← Complex.coe_smul,Matrix.mul_smul,Matrix.smul_mul,Kpz.Rows.ptrA_smul]

lemma scaled_densityAt (i : Fin L) (n : ℕ) :
    (forward ht Q).densityAt n i = ((t^2)^(n+1))⁻¹ • Q.densityAt n i := by
  rw [RationalSquare.densityAt,RationalSquare.densityAt,funext (scaled_density ht Q i n),
    iteratedDeriv_fun_const_smul_field,
    iteratedDeriv_comp_const_smul (contDiff_infty.mp (Q.smooth_density i n) n)]
  dsimp only
  rw [mul_zero,smul_smul,← pow_succ',inv_pow,smul_comm]

lemma same_density (i : Fin L) (c : Flows) :
    (forward ht Q).flowDensity i (scales ht c) = Q.flowDensity i c := by
  change (∑ n ∈ c.support, scales ht c n • (forward ht Q).densityAt n i) =
    ∑ n ∈ c.support, c n • Q.densityAt n i
  refine sum_congr rfl fun n _ => ?_
  rw [scaled_densityAt,scales_apply,smul_smul,mul_comm _ (c n),mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero 2 ht)),mul_one]

lemma same_flow (L : ℕ) [NeZero L] (c : Flows) :
    (forward ht Q).flow L (scales ht c) = Q.flow L c := by
  rw [RationalSquare.flow_density_sum,RationalSquare.flow_density_sum]
  exact sum_congr rfl fun i _ => same_density ht Q i c

variable [NeZero d] [NeZero m] {c : Flows}

omit [NeZero d] [NeZero m] in
private lemma term_ext {A B : LocalTerm d m} (h : ∀ L [NeZero L] (i : Fin L), A.op L i = B.op L i) :
    A = B := by
  have e : A.op = B.op := by funext L _ i; exact h L i
  cases A
  cases B
  simp only at e
  subst_vars
  rfl

omit [NeZero m] in
lemma same_term (hc : width c ≤ m) (hc' : width (scales ht c) ≤ m) :
    (forward ht Q).localTerm hc' = Q.localTerm hc := by
  apply term_ext
  intro L _ i
  exact same_density ht Q i c

lemma same_energy (hc : width c + 1 ≤ m) (hc' : width (scales ht c) + 1 ≤ m) :
    (forward ht Q).cellEnergy hc' = Q.cellEnergy hc :=
  congrArg (fun X : LocalTerm d m => openBond X.bond_herm)
    (same_term ht Q (Nat.le_of_succ_le hc) (Nat.le_of_succ_le hc'))

end Kpz.Yangian.RootConstruction.Rescale
