import Kpz.ThermalTransport.Incoming

/-!
# The cost of replacing a register by its tracial state

The error is linear in the total size of the end perturbations when
that size stays bounded. In particular a stack of n rows with end
terms of size O(1/s) contributes O(n/s) times the Gibbs norm of the
entire insertion, allowing cancellations inside a wave packet.
-/

noncomputable section
open Matrix Kpz.Setting Kpz.Rows Kpz.Rows.Finite Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Auxiliary

variable {d n m : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (η : Bond d) (β : ℝ)

theorem freeNorm_nonneg (X : Obs d n) : 0 ≤ freeNorm η β X := Real.sqrt_nonneg _

theorem freeNorm_op (X : Obs d n) : freeNorm η β X ≤ ‖X‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← moment_free]
  exact moment_le X (freeState_nonnegative _ _ _) (freeState_normalized _ _ _)

theorem freeNorm_eq (X : Obs d n) :
    freeNorm η β X = ‖Weighted.rep (η.HZ 0 n) β X‖ /
      Real.sqrt (partition (η.HZ 0 n) β).re := by
  rw [freeNorm,gibbs_norm_sq _ _ _ (η.HZ_conjTranspose _ _),Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  rfl

theorem freeNorm_smul (z : ℂ) (X : Obs d n) :
    freeNorm η β (z • X) = ‖z‖ * freeNorm η β X := by
  rw [freeNorm_eq,map_smul,norm_smul,freeNorm_eq,mul_div_assoc]

theorem freeNorm_add (X Y : Obs d n) :
    freeNorm η β (X + Y) ≤ freeNorm η β X + freeNorm η β Y := by
  rw [freeNorm_eq,freeNorm_eq,freeNorm_eq,map_add,← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem freeNorm_sum {ι : Type} (s : Finset ι) (f : ι → Obs d n) :
    freeNorm η β (∑ i ∈ s, f i) ≤ ∑ i ∈ s, freeNorm η β (f i) := by
  simp_rw [freeNorm_eq,map_sum]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Real.sqrt_nonneg _)

def incomingFactor (b : ℝ) :=
  Real.exp (trainRate η β*b) * trainRate η β * Real.exp (trainRate η (β/2)*b)

theorem incomingFactor_nonneg (b : ℝ) : 0 ≤ incomingFactor η β b :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (trainRate_nonneg _ _)) (Real.exp_pos _).le

variable {η} {R : Gate α d} (T : Train η R) {b : ℝ}

theorem incoming_linear (n : ℕ) (hb : T.B ≤ b) :
    ‖incomingDensity η β R n - 1‖ ≤ Real.exp (trainRate η β*b) * trainRate η β * T.B := by
  let x := trainRate η β*T.B
  have hx : 0 ≤ x := mul_nonneg (trainRate_nonneg _ _) (T.local_term 0 false).nonneg
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
  refine (incoming_norm β T n).trans ?_
  rw [mul_assoc]
  exact (show Real.exp x - 1 ≤ Real.exp x * x by linarith).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hb (trainRate_nonneg _ _))) hx)

theorem averaged_cost (n : ℕ) (hb : T.B ≤ b) (Y : Obs d (m+1)) :
    freeNorm η β (averagedSweep R (incomingDensity η β R n) Y) ≤
      freeNorm η β (R.TcU Y) + incomingFactor η β b * T.B * freeNorm η β Y := by
  let ρ := incomingDensity η β R n
  let M := auxHom α _ (ρ-1) * swept R Y
  have he : averagedSweep R ρ Y = R.TcU Y + ptrA M := by
    rw [averagedSweep,show ρ = 1+(ρ-1) by abel,map_add,map_one,Matrix.add_mul,
      Matrix.one_mul,Rows.ptrA_add]
    rfl
  rw [he]
  refine (freeNorm_add _ _ _ _).trans (add_le_add le_rfl ((thermal_ptr _ _ _).trans ?_))
  refine (thermal_left _ _ _ _).trans ?_
  have hc := T.cost β (siteHom α _ Y)
  rw [thermal_site] at hc
  have hd := (norm_register (ι := Cfg d (m+1)) (ρ-1)).trans (incoming_linear β T n hb)
  have h₀ := trainRate_nonneg η β
  have h₁ := (T.local_term 0 false).nonneg
  refine (mul_le_mul hd hc (thermal_nonneg _ _ _) (by positivity)).trans ?_
  have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb (trainRate_nonneg η (β/2)))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (freeNorm_nonneg _ _ _))
    (by positivity)).trans_eq ?_
  unfold incomingFactor
  ring

end Kpz.ThermalTransport.Auxiliary
