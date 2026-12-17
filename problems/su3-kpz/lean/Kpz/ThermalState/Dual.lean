import Kpz.ThermalState.Locality
import Kpz.ThermalState.GibbsNorm

/-!
# Operators dual to spin insertions

In a Gibbs state a nonlocal operator can represent an exactly local
functional. Multiplying by the inverse Gibbs weight and the one-site
partial trace of the weight gives such an operator. The inverse weight
cancels in a thermal expectation. A separate expansion in matrix units
will bound the operator itself by imaginary-time locality.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
variable {d n : ℕ} [NeZero d]

open Kpz.CurrentBound

variable (H : Matrix (Cfg d n) (Cfg d n) ℂ) (i : Fin n) (β : ℝ) (q : One d)

/-- The observable representing a local functional at site `i` in
the Gibbs state of `H`. The formula also applies to non-Hermitian probes. -/
def dual := weight H (-β) * (siteMU i).ptr (weight H β) * loc i qᴴ

/-- The defining functional depends on the weight only through the
state applied after the partial trace. -/
theorem gibbs_dual (A : Matrix (Cfg d n) (Cfg d n) ℂ) :
    gibbs H β (dual H i β q * A) = gibbs H β ((siteMU i).ptr (loc i qᴴ * A)) := by
  rw [dual, gibbs, gibbs]
  simp only [← Matrix.mul_assoc, weight_mul_neg, Matrix.one_mul]
  rw [Matrix.mul_assoc, ← (siteMU i).trace_ptr ((siteMU i).ptr (weight H β) * _),
    (siteMU i).ptr_mul_left ((siteMU i).comm_ptr _),
    ← (siteMU i).trace_ptr (weight H β * _), (siteMU i).ptr_mul_right ((siteMU i).comm_ptr _)]

/-- If the test spin is traceless, the functional kills every operator
supported away from its site. -/
theorem gibbs_dual_away (hq : trace q = 0)
    {A : Matrix (Cfg d n) (Cfg d n) ℂ} (ha : (siteMU i).Comm A) :
    gibbs H β (dual H i β q * A) = 0 := by
  rw [gibbs_dual, (siteMU i).ptr_mul_right ha, ptr_loc_self, trace_conjTranspose, hq,
    star_zero, mul_zero, zero_smul, Matrix.zero_mul, gibbs_zero_matrix]

theorem gibbs_dual_zero (hq : trace q = 0) : gibbs H β (dual H i β q) = 0 := by
  simpa using gibbs_dual_away H i β q hq (siteMU i).comm_one

theorem gibbs_dual_centered (hq : trace q = 0)
    (A : Matrix (Cfg d n) (Cfg d n) ℂ) :
    gibbs H β (dual H i β q * centered H β A) = gibbs H β (dual H i β q * A) := by
  rw [centered, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, gibbs_sub, gibbs_smul,
    gibbs_dual_zero H i β q hq, mul_zero, sub_zero]

theorem gibbs_dual_site (hH : Hᴴ = H) (hq : trace q = 0) (j : Fin n) (p : One d) :
    gibbs H β (dual H i β q * loc j p) = if i = j then ntr (qᴴ * p) else 0 := by
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, gibbs_dual, loc_mul_loc, ptr_loc_self, gibbs_smul,
      gibbs_one H β hH, mul_one, ntr, Fintype.card_fin]
  · rw [ite_eq_right hij, gibbs_dual_away H i β q hq (comm_loc_of_ne (Ne.symm hij) p)]

omit [NeZero d] in
/-- Matrix unit expansion. The weight and its inverse only act together
by conjugation on a single local matrix unit. -/
theorem dual_expansion :
    dual H i β q = (d : ℂ)⁻¹ • ∑ a, ∑ b,
      imaginary H β (loc i (eu a b)) * loc i (eu b a) * loc i qᴴ := by
  simp only [dual, MU.ptr, siteMU_E, Fintype.card_fin, Matrix.mul_smul, Matrix.smul_mul,
    Finset.mul_sum, Finset.sum_mul, imaginary, Matrix.mul_assoc]

omit [NeZero d] in
theorem dual_away {j : Fin n} (hji : j ≠ i) (hj : (siteMU j).Comm H) :
    (siteMU j).Comm (dual H i β q) := by
  have hc (t : ℝ) : (siteMU j).Comm (weight H t) := fun a b =>
    (commute_weight H t (show Commute H ((siteMU j).E a b) from hj a b)).eq
  refine (siteMU j).comm_mul ((siteMU j).comm_mul (hc _) ?_) (comm_loc_of_ne hji.symm _)
  exact (siteMU j).comm_ptr_of_comm (siteMU i) (siteMU_commutes hji) (hc β)

omit [NeZero d] in
theorem norm_eu_le (a b : Fin d) : ‖eu a b‖ ≤ 1 := by
  have hp := (Matrix.l2_opNorm_conjTranspose_mul_self (eu b b)).symm
  rw [conjTranspose_eu, eu_mul_eu, ite_eq_left rfl] at hp
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self (eu a b)
  rw [conjTranspose_eu, eu_mul_eu, ite_eq_left rfl] at hh
  have hb : ‖eu b b‖ ≤ 1 := by nlinarith
  nlinarith

end Kpz.ThermalState
