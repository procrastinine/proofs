import Kpz.ThermalTransport.RegisterState

/-!
# An arbitrary gap in the sequence of renewal blocks

Whatever the physical density of a fresh block, the squared error
increases by at most the square of the register dimension. Crucially
the estimate applies once to a whole interval of sites. The incoming
register can keep all its memory throughout that interval.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound
  Kpz.ThermalState Kpz.ThermalState.Block Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α] {d n m : ℕ} [NeZero d]
    (R : Gate α d) (P : Obs d n) (Q : Obs d m) (M : Joint α d m)

omit [DecidableEq α] in
theorem square_pad_right (hp : ntr P = 1) :
    square (pad (n+m) n M) (tensor P Q) = square M Q := by
  rw [square,square,average_apply,average_apply,← pad_star,← pad_mul _ _ le_rfl,
    ptrA_pad,tensor,Matrix.mul_assoc,← padL_mul le_rfl,
    ntr_separate (prefix_before _) (pad_after _),ntr_pad (by omega),ntr_pad le_rfl,hp,one_mul]

theorem commute_prefix :
    Commute (siteHom α _ (padL d 0 (n+m) n m Q)) (R.Uk n) ∧
      Commute (siteHom α _ (padL d 0 (n+m) n m Q)) (R.Uk n)ᴴ :=
  R.commute_Uk n (fun i hi => R.commute_siteHom_Rg (fun a b => pad_after Q i hi a b))

theorem extendLeft_site :
    extendLeft R (n+m) n (siteHom α _ Q) = siteHom α _ (padL d 0 (n+m) n m Q) := by
  rw [extendLeft_eq,pad_site,Matrix.mul_assoc,(commute_prefix (n := n) R Q).1.eq,
    ← Matrix.mul_assoc,(R.Uk_unitary n).1,Matrix.one_mul]

variable [Nonempty α]

theorem residual_extendLeft :
    residual (extendLeft R (n+m) n (residual M)) =
      residual (extendLeft R (n+m) n M) := by
  have h (D : Obs d m) : residual (extendLeft R (n+m) n (siteHom α _ D)) = 0 := by
    rw [extendLeft_site,residual_eq,Gate.ptrA_siteHomG,sub_self]
  rw [residual_eq M,map_sub,map_sub,h,sub_zero]

theorem register_decomposition (A : Matrix α α ℂ) :
    registerSweep R A (n+m) = extendLeft R (n+m) n (registerSweep R A m) := by
  rw [registerSweep,registerSweep,extendLeft_full R _ le_rfl,pad_aux,R.Uk_eq_Ug]

theorem restricted_error (A : Matrix α α ℂ) :
    residual (registerSweep R A (n+m)) =
      residual (extendLeft R (n+m) n (residual (registerSweep R A m))) := by
  rw [residual_extendLeft,register_decomposition]

theorem square_gap (hp : ntr P = 1) (ht : 0 ≤ tensor P Q) :
    square (extendLeft R (n+m) n M) (tensor P Q) ≤
      (Fintype.card α:ℝ)^2 * square M Q := by
  let X := pad (n+m) n M
  let U := R.Uk (r := n+m) n
  have hu : U * Uᴴ = 1 := (R.Uk_unitary n).2
  have hu' : Uᴴ * U = 1 := (R.Uk_unitary n).1
  have he : (Uᴴ * X * U)ᴴ * (Uᴴ * X * U) = Uᴴ * (Xᴴ*X) * U := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ,hu,Matrix.one_mul]
  have hc : Commute (siteHom α _ (ptrA (Xᴴ*X))) U := by
    unfold X U
    rw [← pad_star,← pad_mul _ _ le_rfl,ptrA_pad]
    exact (commute_prefix R _).1
  have hi := sandwich_mono (pinching (show 0 ≤ Xᴴ * X from star_mul_self_nonneg _)) U
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc _ (siteHom _ _ _),hc.eq,
    ← Matrix.mul_assoc _ U,hu',Matrix.one_mul] at hi
  change average ((Uᴴ * X * U)ᴴ * (Uᴴ * X * U)) (tensor P Q) ≤ _
  rw [he,← square_pad_right P Q M hp]
  refine (average_mono _ _ _ ht hi).trans_eq ?_
  rw [average_smul,average_apply,Gate.ptrA_siteHomG]
  rfl

/-- Squared nontrivial-register mass in a prescribed physical density. -/
def mass (A : Matrix α α ℂ) (n : ℕ) : Obs d n →ₗ[ℝ] ℝ :=
  square (residual (registerSweep R A n))

theorem mass_gap (A : Matrix α α ℂ) (hp : 0 ≤ P) (hp' : ntr P = 1) (hq : 0 ≤ Q) :
    mass R A (n+m) (tensor P Q) ≤ (Fintype.card α:ℝ)^2 * mass R A m Q := by
  rw [mass,restricted_error]
  exact (square_residual _ _ (tensor_nonnegative hp hq)).trans
    (square_gap R P Q _ hp' (tensor_nonnegative hp hq))

end Kpz.ThermalTransport.Auxiliary
