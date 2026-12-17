import Kpz.ThermalRegister.CutMetric
import Kpz.ThermalTransport.StackLimit
import Kpz.ThermalTransport.Volume

/-!
# Passing a finite propagation estimate to the thermal norm

Testing against every local observable allows finite-volume
operator-norm errors to pass directly to the thermal Hilbert space.
Only convergence of the connected two-point function is needed.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace GibbsLimit

open Kpz.Singlet Filter
open scoped Topology

variable [NeZero d] {η : Bond d} {β : ℝ} (G : GibbsLimit η β)

open scoped InnerProductSpace

theorem norm_le_of_real_error (v w : Loc d) (t : ℝ) {D : ℝ} (hd : 0 ≤ D)
    (he : ∀ᶠ n in atTop, ‖evo (chainH η n) t (inBox n 0 v) - inBox n 0 w‖ ≤ D) :
    ‖G.form.U t (G.form.embed v) - G.form.embed w‖ ≤ D := by
  let X := G.form.U t (G.form.embed v) - G.form.embed w
  have h (u : Loc d) : ‖⟪G.form.embed u,X⟫_ℂ‖ ≤ ‖G.form.embed u‖ * D := by
    unfold X
    rw [inner_sub_right]
    apply le_of_tendsto_of_tendsto
      ((G.tendsto_open_pair u v t).sub (G.tendsto_open_static u w)).norm
      ((G.deviation_limit u).mul_const D)
    filter_upwards [he] with n hn
    have hh := chain_Hermitian η n
    rw [openPair,openPair,evo_zero_time,← covariance_sub_right]
    exact (deviation_cauchy _ _ _ _ hh).trans (mul_le_mul_of_nonneg_left
      ((deviation_le _ _ _ hh).trans ((thermalNorm_le _ _ _ hh).trans hn)) (Real.sqrt_nonneg _))
  have hb : ‖⟪X,X⟫_ℂ‖ ≤ ‖X‖ * D :=
    DenseRange.induction_on (p := fun Y => ‖⟪Y,X⟫_ℂ‖ ≤ ‖Y‖ * D) G.form.dense X
      (isClosed_le (continuous_id.inner continuous_const).norm
        (continuous_id.norm.mul continuous_const)) h
  rw [inner_self_eq_norm_sq_to_K,norm_pow] at hb
  simp only [RCLike.norm_ofReal,abs_norm] at hb
  change ‖X‖ ≤ D
  nlinarith [norm_nonneg X]

end GibbsLimit
end Kpz.ThermalTransport
