import Kpz.ThermalTransport.Band

/-!
# A current band with incoming state from a free chain

The tracial part of the incoming register is estimated one bond at a
time by interior scattering. For the remainder the estimate uses the
norm of the whole band. This distinction gives a square root of the
band length in the term that is only first order in the end cost.
-/

noncomputable section
open Matrix Finset Real Kpz.Setting Kpz.Rows Kpz.Rows.Finite Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.GibbsLimit
open Auxiliary Renewal

variable {d n m s p k L c r : ℕ} [NeZero d] {η : Bond d} {β C θ b z δ : ℝ}
    {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {R : Gate α d}
    {q : One d} (g : GibbsLimit η β)

def interiorCost (q : One d) (k r : ℕ) (C θ b δ : ℝ) :=
  g.scaleCurrent q * (exp (trainRate η (β/2) * b) *
    (C * (θ^k + ((r:ℝ)+1)^2 / 2^k) + δ * ‖η.jcur2 q‖))

theorem interiorCost_nonneg (q : One d) (k r : ℕ) (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (b : ℝ) (hδ : 0 ≤ δ) : 0 ≤ g.interiorCost q k r C θ b δ :=
  mul_nonneg (g.scaleCurrent_nonneg _) (by positivity)

theorem band_scattering (S : Scale (Z η β)) (T : Train η R) (h : InsideBound η β q R s C θ p)
    (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hk : 3 ≤ k) (hkm : k ≤ m)
    (hs : C * ((1+k+k+k:ℕ):ℝ)^p * sqrt (r+1) ≤ s) (hb : (m:ℝ)*T.B ≤ b)
    (hz : 1 < z) (hδ : 0 ≤ δ)
    (ht : ∑ js ∈ pieces (r+1), (law η β S).conditioned (r+1) js * lengthCost z js ≤ z^k*δ^2)
    (x : ℝ) (_hl : L ≤ c) (hr : c+L+2 ≤ r+1) :
    freeNorm η β ((R.pow m).TcU (bandAt (g.testBond q) x L c (r+1))) ≤
      (2*(L:ℝ)+1)*g.interiorCost q k r C θ b δ := by
  change freeNorm η β ((R.pow m).TcUL _) ≤ _
  rw [bandAt,map_sum]
  refine (freeNorm_sum _ _ _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ lagInterval L, g.interiorCost q k r C θ b δ := by
      refine sum_le_sum fun i hi => ?_
      simp only [lagInterval,mem_Icc] at hi
      rw [map_smul,freeNorm_smul,norm_ph,one_mul,testBond,map_smul,map_smul,freeNorm_smul,
        ← scaleCurrent,Complex.norm_of_nonneg (g.scaleCurrent_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (interior_power S T h hC hθ (by omega) hk hs (by omega) hz ht hδ le_rfl hkm hb)
          (g.scaleCurrent_nonneg _)
    _ = _ := by rw [sum_const,nsmul_eq_mul,lag_card]; push_cast; rfl

def bandCost (q : One d) (k r L : ℕ) (C θ b δ B : ℝ) :=
  (2*(L:ℝ)+1)*g.interiorCost q k r C θ b δ +
    incomingFactor η β b * B * (g.bandConstant q * sqrt (2*(L:ℝ)+1))

theorem bandCost_nonneg (q : One d) (k r L : ℕ) (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (b : ℝ) (hδ : 0 ≤ δ) {B : ℝ} (hB : 0 ≤ B) : 0 ≤ g.bandCost q k r L C θ b δ B :=
  add_nonneg (mul_nonneg (by positivity) (g.interiorCost_nonneg _ _ _ hC hθ _ hδ))
    (mul_nonneg (mul_nonneg (incomingFactor_nonneg _ _ _) hB)
      (mul_nonneg (g.bandConstant_nonneg _) (sqrt_nonneg _)))

theorem band_averaged (S : Scale (Z η β)) (T : Train η R)
    (hsym : CurrentSymmetry η q R)
    (h : InsideBound η β q R s C θ p)
    (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hk : 3 ≤ k) (hkm : k ≤ m)
    (hs : C * ((1+k+k+k:ℕ):ℝ)^p * sqrt (r+1) ≤ s) (hb : (m:ℝ)*T.B ≤ b)
    (hz : 1 < z) (hδ : 0 ≤ δ)
    (ht : ∑ js ∈ pieces (r+1), (law η β S).conditioned (r+1) js * lengthCost z js ≤ z^k*δ^2)
    (x : ℝ) (hl : L ≤ c) (hr : c+L+2 ≤ r+1) (n : ℕ) :
    freeNorm η β (averagedSweep (R.pow m) (incomingDensity η β (R.pow m) n)
      (bandAt (g.testBond q) x L c (r+1))) ≤
      g.bandCost q k r L C θ b δ (m*T.B) := by
  have hb' : (T.stackTrain m).B ≤ b := by rwa [T.stackTrain_cost]
  refine (averaged_cost β (T.stackTrain m) n hb' _).trans ?_
  rw [T.stackTrain_cost]
  exact add_le_add (g.band_scattering S T h hC hθ hk hkm hs hb hz hδ ht x hl hr)
    (mul_le_mul_of_nonneg_left (g.free_band hsym x hl hr)
      (mul_nonneg (incomingFactor_nonneg _ _ _)
        (mul_nonneg (Nat.cast_nonneg _) (T.local_term 0 false).nonneg)))

end Kpz.ThermalTransport.GibbsLimit
