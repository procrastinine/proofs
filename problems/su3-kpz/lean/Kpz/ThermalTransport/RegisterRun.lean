import Kpz.ThermalTransport.RegisterGap
import Kpz.Rows.Absorb

/-!
# A run of fresh tracial sites before an arbitrary density

The tracial absorption estimate also controls every correlated state
on the untouched sites. Multiplying the input on the right by the
square root of that state's density preserves the commutation relations
of the fresh sites. The resulting Hilbert–Schmidt norm is precisely the
weighted error required by the renewal argument.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound
  Kpz.ThermalState Kpz.ThermalState.Block Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α] {d n m : ℕ} [NeZero d]
    (R : Gate α d) (P : Obs d n) (Q : Obs d m) (M : Joint α d m)

variable [Nonempty α] {C c L : ℝ}

theorem pad_avoid {j : Fin (n+m)} (hj : j.val < n) :
    (SU α j).Comm (pad (n+m) n M) := by
  rw [decompose M]
  simp only [map_sum,pad_mul _ _ le_rfl,pad_site,pad_aux]
  refine (SU α j).comm_sum _ fun a _ => (SU α j).comm_sum _ fun b _ =>
    (SU α j).comm_mul (comm_siteHom_of (pad_after _ j hj)) ?_
  intro i l
  exact aux_site_comm _ _

theorem square_run (ha : R.Absorbs C c L) (n : ℕ) (hq : 0 ≤ Q) :
    square (residual (extendLeft R (n+m) n M)) (tensor (1:Obs d n) Q) ≤
      (C * Real.exp (-(c*n/L)))^2 * square M Q := by
  let B := CFC.sqrt Q
  have hB : B * Bᴴ = Q := by
    rw [show Bᴴ = B from IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg Q)]
    exact CFC.sqrt_mul_sqrt_self Q
  let D := padL d 0 (n+m) n m B
  have hD : D * Dᴴ = tensor (1:Obs d n) Q := by
    unfold D
    rw [tensor,padL_one,Matrix.one_mul,← Experiment.pad_adjoint,← padL_mul le_rfl,hB]
  let Y := pad (n+m) n M * siteHom α _ D
  have hY : Y = pad (n+m) n (M * siteHom α _ B) := by
    rw [pad_mul _ _ le_rfl,pad_site]
  have hcomm : ∀ j ∈ lk (n+m) n, (SU α j).Comm Y := by
    intro j hj
    rw [hY]
    exact pad_avoid _ (lk_lt n j hj)
  have he : residual (extendLeft R (n+m) n M) * siteHom α _ D =
      residual ((R.Uk n)ᴴ * Y * R.Uk n) := by
    rw [← residual_right,extendLeft_eq]
    simp only [Y,D,Matrix.mul_assoc,(commute_prefix (n := n) R B).1.eq]
  have h := ha (n+m) (lk _ n) (lk_nodup n) Y hcomm
  rw [← R.Uk_eq_Ul,lk_length n (by omega)] at h
  rw [← square_pad_right (1:Obs d n) Q M ntr_one,square_weighted _ _ hD,
    square_weighted _ _ hD,he,mul_left_comm ((C * _)^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← mul_pow,residual_eq]
  exact pow_le_pow_left₀ (hn_nonneg _) h 2

theorem mass_run (ha : R.Absorbs C c L) (n : ℕ) (A : Matrix α α ℂ) (hq : 0 ≤ Q) :
    mass R A (n+m) (tensor (1:Obs d n) Q) ≤
      (C * Real.exp (-(c*n/L)))^2 * mass R A m Q := by
  rw [mass,restricted_error]
  exact square_run R Q _ ha n hq

theorem norm_registerSweep (A : Matrix α α ℂ) (n : ℕ) :
    ‖registerSweep R A n‖ ≤ ‖A‖ := by
  let U := R.Ug (r := n)
  have hU : ‖U‖ = 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self U
    rw [show Uᴴ * U = 1 from R.Ug_unitary.1,norm_one] at h
    nlinarith [norm_nonneg U]
  let f : Matrix α α ℂ →⋆ₐ[ℂ] Joint α d n :=
    { auxHom α (Cfg d n) with map_star' := fun X => (conjTranspose_auxHom X).symm }
  calc
    ‖registerSweep R A n‖ = ‖Uᴴ * f A * U‖ := rfl
    _ ≤ ‖Uᴴ * f A‖ * ‖U‖ := norm_mul_le _ _
    _ ≤ ‖Uᴴ‖ * ‖f A‖ * ‖U‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ ‖A‖ := by
      rw [Matrix.l2_opNorm_conjTranspose,hU,one_mul,mul_one]
      exact NonUnitalStarAlgHom.norm_apply_le f A

theorem mass_bounds (A : Matrix α α ℂ) (hp : 0 ≤ P) (hp' : ntr P = 1) :
    0 ≤ mass R A n P ∧ mass R A n P ≤ ‖A‖^2 + 1 := by
  refine ⟨square_nonneg _ P hp,(square_residual _ P hp).trans ?_⟩
  exact (square_le _ P hp hp').trans ((pow_le_pow_left₀ (norm_nonneg _)
    (norm_registerSweep R A n) 2).trans (le_add_of_nonneg_right zero_le_one))

end Kpz.ThermalTransport.Auxiliary
