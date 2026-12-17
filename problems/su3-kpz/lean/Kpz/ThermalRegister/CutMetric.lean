import Kpz.ThermalRegister.CutOrthogonal
import Kpz.ThermalRegister.CutCompression

/-!
# The Gibbs norm on a finite cut

The norm is the square root of the ordinary second moment. A bound
on a projection is expressed by duality against every test on the
specified half, without an operator norm restriction on those tests.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (β : ℝ) (X Y : Matrix ι ι ℂ)

def thermalNorm := Real.sqrt (gibbs H β (Xᴴ * X)).re

lemma thermalNorm_nonneg : 0 ≤ thermalNorm H β X := Real.sqrt_nonneg _

variable [Nonempty ι] (h : Hᴴ = H)

include h in
lemma thermalNorm_sq : thermalNorm H β X ^ 2 = (gibbs H β (Xᴴ * X)).re :=
  Real.sq_sqrt (gibbs_nonneg _ _ _ h)

include h in
lemma thermalNorm_le : thermalNorm H β X ≤ ‖X‖ :=
  Real.sqrt_le_iff.mpr ⟨norm_nonneg _,gibbs_square_le _ _ _ h⟩

include h in
lemma thermalNorm_pair :
    ‖gibbs H β (Xᴴ * Y)‖ ≤ thermalNorm H β X * thermalNorm H β Y := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (thermalNorm_nonneg _ _ _)
    (thermalNorm_nonneg _ _ _))).mp
  rw [mul_pow,thermalNorm_sq _ _ _ h,thermalNorm_sq _ _ _ h]
  exact gibbs_cauchy _ _ _ _ h

include h in
lemma thermalNorm_rep :
    thermalNorm H β X = ‖Weighted.rep H β X‖ / Real.sqrt (partition H β).re := by
  rw [thermalNorm,gibbs_norm_sq H X β h,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  rfl

include h in
lemma thermalNorm_add :
    thermalNorm H β (X+Y) ≤ thermalNorm H β X + thermalNorm H β Y := by
  rw [thermalNorm_rep _ _ _ h,thermalNorm_rep _ _ _ h,thermalNorm_rep _ _ _ h,map_add,← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

include h in
lemma thermalNorm_smul (c : ℂ) :
    thermalNorm H β (c • X) = ‖c‖ * thermalNorm H β X := by
  rw [thermalNorm_rep _ _ _ h,thermalNorm_rep _ _ _ h,map_smul,norm_smul,mul_div_assoc]

include h in
lemma thermalNorm_left :
    thermalNorm H β (X*Y) ≤ ‖X‖ * thermalNorm H β Y := by
  rw [thermalNorm_rep _ _ _ h,thermalNorm_rep _ _ _ h,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (Weighted.left _ _ _ _) (Real.sqrt_nonneg _)

include h in
lemma thermalNorm_right :
    thermalNorm H β (X*Y) ≤ ‖imaginary H (β/2) Y‖ * thermalNorm H β X := by
  rw [thermalNorm_rep _ _ _ h,thermalNorm_rep _ _ _ h,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (Weighted.right _ _ _ _) (Real.sqrt_nonneg _)

end

end Auxiliary

namespace Train

open Filter
open scoped Topology

variable [NeZero d] {η : Bond d}
    (T : Train η R) (β : ℝ)

def rms (n : ℕ) (X : Joint α d (edges n+1)) := thermalNorm (T.centre n) β X

def NormBound (A : CutSeries α d) (D : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, T.rms β n (A n) ≤ D+ε

def HalfBound (b : Bool) (A : CutSeries α d) (D : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ B : Joint α d (edges n+1), Half b (n+2) B →
      ‖gibbs (T.centre n) β (Bᴴ * A n)‖ ≤ (D+ε) * T.rms β n B

variable (n : ℕ) (X Y : Joint α d (edges n+1))

lemma rms_nonneg : 0 ≤ T.rms β n X := thermalNorm_nonneg _ _ _

variable [Nonempty α]

lemma rms_sq : T.rms β n X ^ 2 = (gibbs (T.centre n) β (Xᴴ * X)).re :=
  thermalNorm_sq _ _ _ (T.centre_herm n)

lemma rms_le : T.rms β n X ≤ ‖X‖ := thermalNorm_le _ _ _ (T.centre_herm n)

lemma rms_pair :
    ‖gibbs (T.centre n) β (Xᴴ * Y)‖ ≤ T.rms β n X * T.rms β n Y :=
  thermalNorm_pair _ _ _ _ (T.centre_herm n)

lemma rms_add :
    T.rms β n (X+Y) ≤ T.rms β n X + T.rms β n Y :=
  thermalNorm_add _ _ _ _ (T.centre_herm n)

lemma rms_smul (c : ℂ) : T.rms β n (c • X) = ‖c‖ * T.rms β n X :=
  thermalNorm_smul _ _ _ (T.centre_herm n) c

end Train
end Kpz.ThermalTransport
