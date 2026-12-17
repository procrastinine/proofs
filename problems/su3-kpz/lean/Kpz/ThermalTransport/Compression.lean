import Kpz.ThermalTransport.TrainCost
import Kpz.ThermalTransport.RegisterState
import Kpz.ThermalTransport.Deviation
import Kpz.ThermalState.BlockSegment

/-!
# Finite thermal row bounds

Taking the partial trace over the auxiliary register is contractive in
the product of the tracial register and an arbitrary physical state.
Combining this with the train estimate bounds an arbitrary number of
successive finite channels in the free Gibbs norm. The corresponding
bound on variances survives subtraction of scalar observables.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

section General

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {H : Matrix ι ι ℂ} {K : Matrix κ κ ℂ} (β : ℝ)

theorem deviation_scalar (hH : Hᴴ = H) (A : Matrix ι ι ℂ) (z : ℂ) :
    deviation H β (A - z • 1) = deviation H β A := by
  have he : centered H β (A-z • 1) = centered H β A := by
    rw [centered,centered,gibbs_sub,gibbs_smul,gibbs_one H β hH,mul_one,sub_smul]
    abel
  rw [deviation_eq _ _ _ hH,deviation_eq _ _ A hH,he]

theorem deviation_map (hH : Hᴴ = H) (hK : Kᴴ = K)
    (u : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (hu : u 1 = 1) {C : ℝ}
    (hb : ∀ A, Real.sqrt (gibbs K β ((u A)ᴴ * u A)).re ≤
      C * Real.sqrt (gibbs H β (Aᴴ * A)).re) (A : Matrix ι ι ℂ) :
    deviation K β (u A) ≤ C * deviation H β A := by
  have h := (deviation_le _ _ _ hK).trans (hb (centered H β A))
  rw [show u (centered H β A) = u A - gibbs H β A • 1 by
    rw [centered,map_sub,map_smul,hu],deviation_scalar β hK,← centered_pair H A A β hH] at h
  exact h

end General

namespace Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d n : ℕ} [NeZero d] (η : Bond d) (β : ℝ)

theorem square_ptr (M : Joint α d n) (P : Obs d n) (hp : 0 ≤ P) :
    square (siteHom α _ (ptrA M)) P ≤ square M P := by
  have h : CFC.sqrt P * (CFC.sqrt P)ᴴ = P := by
    rw [show (CFC.sqrt P)ᴴ = CFC.sqrt P from IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg P)]
    exact CFC.sqrt_mul_sqrt_self P
  rw [square_weighted _ P h,square_weighted M P h,← map_mul,← Kpz.Rows.Finite.ptrA_mul_siteHom]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_of_le_of_eq (le_add_of_nonneg_left (sq_nonneg _)) (hn_sq_pyth _).symm

/-- Uncentered norm of a finite observable in a free thermal chain. -/
def freeNorm (A : Obs d n) := Real.sqrt (gibbs (η.HZ 0 n) β (Aᴴ*A)).re

theorem thermal_site (A : Obs d (n+1)) : thermal η β (siteHom α _ A) = freeNorm η β A := by
  rw [thermal,free,conjTranspose_siteHom,← map_mul,gibbs_joint,Gate.ptrA_siteHomG]
  rfl

theorem thermal_ptr (M : Joint α d (n+1)) : freeNorm η β (ptrA M) ≤ thermal η β M := by
  have h := square_ptr M _ (Block.freeState_nonnegative η β (n+1))
  simp only [square,average_apply,Block.freeState_eval,conjTranspose_siteHom,← map_mul,
    Gate.ptrA_siteHomG] at h
  rw [thermal,free,gibbs_joint]
  exact Real.sqrt_le_sqrt h

end Auxiliary

namespace Train
open Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d n : ℕ} [NeZero d] {η : Bond d} {R : Gate α d} (T : Train η R)
    (β : ℝ) (A : Obs d (n+1))

theorem compressed : freeNorm η β (R.TcU A) ≤
    Real.exp (trainRate η (β/2) * T.B) * freeNorm η β A := by
  rw [Gate.TcU]
  exact (thermal_ptr _ _ _).trans ((T.cost β _).trans_eq (by rw [thermal_site]))

theorem compressed_reverse : freeNorm η β (R.TcA A) ≤
    Real.exp (trainRate η (β/2) * T.B) * freeNorm η β A := by
  rw [Gate.TcA]
  exact (thermal_ptr _ _ _).trans ((T.reverseCost β _).trans_eq (by rw [thermal_site]))

theorem compressed_variance : deviation (η.HZ 0 (n+1)) β (R.TcU A) ≤
    Real.exp (trainRate η (β/2) * T.B) * deviation (η.HZ 0 (n+1)) β A :=
  deviation_map β (η.HZ_conjTranspose _ _) (η.HZ_conjTranspose _ _)
    R.TcUL R.TcU_one (T.compressed β) A

theorem compressed_reverse_variance : deviation (η.HZ 0 (n+1)) β (R.TcA A) ≤
    Real.exp (trainRate η (β/2) * T.B) * deviation (η.HZ 0 (n+1)) β A :=
  deviation_map β (η.HZ_conjTranspose _ _) (η.HZ_conjTranspose _ _)
    R.TcAL R.TcA_one (T.compressed_reverse β) A

theorem stack (k : ℕ) : freeNorm η β ((R.TcU^[k]) A) ≤
    Real.exp (trainRate η (β/2) * (k*T.B)) * freeNorm η β A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ,add_mul,one_mul,add_comm _ T.B,
      mul_add,Real.exp_add,mul_assoc]
    exact (T.compressed β _).trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)

/-- No factor depending on the number of rows is needed if the sum of
their end perturbations stays bounded. -/
theorem stack_le {k : ℕ} {B : ℝ} (hb : (k:ℝ)*T.B ≤ B) :
    freeNorm η β ((R.TcU^[k]) A) ≤ Real.exp (trainRate η (β/2) * B) * freeNorm η β A :=
  (T.stack β A k).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb (trainRate_nonneg _ _)))
      (Real.sqrt_nonneg _))

end Train
end Kpz.ThermalTransport
