import Kpz.ThermalCurrent.SpinSeries
import Kpz.ThermalState.MarkEstimate

/-!
# The current error inside the marked interval

The current does not see the bare register spin. Subtracting it before
taking norms costs a factor proportional to the marked length, with no
factor proportional to the register spin.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.ThermalState.Block

variable [NeZero d] [Nonempty α] {η : Bond d} {β : ℝ}
  {R : Gate α d} {Q : Matrix α α ℂ} {v : Fin N → ℝ}

theorem vertex_cost_le {q : One d}
    (hc : Commute R.R (auxHom α (Fin d) Q + siteHom α (Fin d) q)) :
    vertexCost R Q ≤ 2 * ‖q‖ := by
  let X := auxHom α (Fin d) Q
  let Y := siteHom α (Fin d) q
  have h : X * R.R - R.R * X = R.R * Y - Y * R.R := by
    have h' : R.R * (X+Y) = (X+Y)*R.R := hc.eq
    rw [Matrix.mul_add, Matrix.add_mul] at h'
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [← h', add_comm])
  unfold vertexCost
  rw [h]
  refine (norm_sub_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans ?_)
  rw [norm_unitary R.unit_left, one_mul, mul_one, two_mul]
  exact add_le_add (norm_siteHom α _) (norm_siteHom α _)

theorem ptr_sweep (R : Gate α d) (hq : ntr Q = 0) (l : ℕ) :
    ‖ptrA (registerSweep R Q l)‖ ≤ l * vertexCost R Q := by
  have ht : ptrA (auxHom α (Cfg d l) Q) = 0 := by
    change trL (Q ⊗ₖ (1 : Obs d l)) = 0
    rw [trL_kron, hq, zero_smul]
  have h := (norm_ptrA _).trans (sweep_cost R Q l)
  rwa [← ptrAL_apply, map_sub, ptrAL_apply, ptrAL_apply, ht, sub_zero] at h

theorem ptr_prefix (R : Gate α d) (hq : ntr Q = 0) {l : ℕ} (hl : l ≤ n) :
    ‖ptrA (prefixRegister R Q n l)‖ ≤ n * vertexCost R Q := by
  rw [prefixRegister_eq_pad R Q hl, ptrA_pad]
  refine ((Kpz.Experiment.norm_padL_le (by omega : 0+l ≤ n) 0 _).trans
    (ptr_sweep R hq l)).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (norm_nonneg _)

namespace Insertion

variable (η β R) {χ : ℝ}

theorem current_early {X : Obs d 2} (hq : ntr Q = 0) (m : Mark)
    (a : ℤ) (ha : a < Mark.endpoint m) :
    ‖(Insertion.current X).leftPart η β R Q χ m a‖ ≤
      (‖X‖ * vertexCost R Q / |χ|) * (Mark.width m:ℝ)^1 := by
  have h₁ : ((Mark.left m:ℤ)+1+a).toNat ≤ Mark.width m := by
    unfold Mark.endpoint at ha
    unfold Mark.width
    omega
  let X' := padL d 0 (Mark.width m) (Mark.left m) 2 X
  let Y := prefixRegister R Q (Mark.width m) ((Mark.left m:ℤ)+1+a).toNat
  change ‖ntr (Mark.matrix η β m * ptrA ((siteHom α _ X')ᴴ * Y)) / (χ:ℂ)‖ ≤ _
  rw [conjTranspose_siteHom, Kpz.Rows.Finite.ptrA_siteHom_mul,
    norm_div, Complex.norm_real, Real.norm_eq_abs, pow_one, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ((state_estimate (Mark.nonnegative η β m)
    (Mark.normalized η β m) _).trans ((norm_mul_le ..).trans ?_)) (abs_nonneg _)
  rw [Matrix.l2_opNorm_conjTranspose, mul_assoc, mul_comm (vertexCost _ _)]
  exact mul_le_mul (Kpz.Experiment.norm_padL_le (Mark.bounds m) 0 X)
    (ptr_prefix R hq h₁) (norm_nonneg _) (norm_nonneg _)

omit [Nonempty α] in
theorem current_full (Q : Matrix α α ℂ) (X : Obs d 2) (m : Mark) :
    (Insertion.current X).amplitude η β R Q χ m =
      markedPair η β Xᴴ (fun l => ptrA (registerSweep R Q l)) m / (χ:ℂ) := by
  change ntr (Mark.matrix η β m *
    ptrA ((siteHom α _ (padL d 0 (Mark.width m) (Mark.left m) 2 X))ᴴ *
      registerSweep R Q (Mark.width m))) / (χ:ℂ) = _
  rw [conjTranspose_siteHom, Kpz.Rows.Finite.ptrA_siteHom_mul,
    ← Kpz.Experiment.pad_adjoint]
  rfl

end Insertion
end Kpz.ThermalCurrent
