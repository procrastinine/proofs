import Kpz.ThermalTransport.NearMark

/-!
# The near part of the current pairing in finite volume

The marked renewal estimate combines the typical scattering bound
with the exact norm control on the incoming density. Only one length
moment is used for the entire band.
-/

noncomputable section
open Matrix Finset Real Kpz.Setting Kpz.Rows Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.GibbsLimit
open Auxiliary Renewal

variable {d n m s p k L c r l w i j : ℕ} [NeZero d] {η : Bond d}
    {β C θ b z z' δ : ℝ}
    {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {R : Gate α d}
    {q : One d}
    {X : Obs d n} (g : GibbsLimit η β)

def nearCost (q : One d) (k w L : ℕ) (C θ b δ B : ℝ) :=
  2*((k:ℝ)+1)*(correctionBound η (β/2)^4 * g.bandCost q k w L C θ b δ B) +
    δ*((2*(L:ℝ)+1)*‖g.testBond q‖)

def farCost (q : One d) (m k s : ℕ) (D : ℝ) (e : ℕ) (δ : ℝ) :=
  2*((k:ℝ)+1)*g.exteriorCost q m k s D e + δ*‖g.testBond q‖

theorem farCost_nonneg (q : One d) (m k s : ℕ) {D : ℝ} (hD : 0 ≤ D) (e : ℕ) (hδ : 0 ≤ δ) :
    0 ≤ g.farCost q m k s D e δ :=
  add_nonneg (mul_nonneg (by positivity) (g.exteriorCost_nonneg _ _ _ _ hD _))
    (mul_nonneg hδ (norm_nonneg _))

theorem near_lag (S : Scale (Z η β)) (T : Train η R)
    (hsym : CurrentSymmetry η q R)
    (h : InsideBound η β q R s C θ p)
    (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hk : 3 ≤ k) (hkm : k ≤ m)
    (hs : C * ((1+k+k+k:ℕ):ℝ)^p * sqrt (w+1) ≤ s) (hb : (m:ℝ)*T.B ≤ b)
    (hz : 1 < z) (hz' : 1 < z') (hδ : 0 ≤ δ)
    (ht : ∑ js ∈ pieces (w+1), (law η β S).conditioned (w+1) js * lengthCost z js ≤ z^k*δ^2)
    (ht' : ∑ u ∈ fitting l r, chance (law η β S) l r u * z'^Mark.width u ≤ z'^k * δ^2)
    (hn : l+r+2 = n) (ha : k < l) (hx : Within X i j) (hx' : l ≤ i) (hj : j ≤ n)
    (hl : L ≤ c) (hr : c+k+L+2 ≤ w+1) (hw : l+(w+1) ≤ n) (x : ℝ) :
    ‖gibbs (η.HZ 0 n) β (Xᴴ * (R.pow m).TcU
      (bandAt (g.testBond q) x L (l+c) n))‖ ≤
      freeNorm η β X * g.nearCost q k w L C θ b δ (m*T.B) := by
  have hM := g.bandCost_nonneg q k w L hC hθ b hδ
    (mul_nonneg (Nat.cast_nonneg m) (T.local_term 0 false).nonneg)
  refine (mark_bound S hn X _ (mul_nonneg (show 0 ≤ correctionBound η (β/2)^4 by positivity) hM)
    hz' hδ ht' ?_).trans ?_
  · intro u hm h'
    exact near_mark hn hm h' ha hx hx' hj _ x hl hr hw
      (fun o ho ho' => g.band_averaged S T hsym h hC hθ hk hkm hs hb hz hδ ht x ho ho')
  unfold nearCost
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((sweep_op _ _).trans (bandAt_op _ _ (by omega) (by omega))) hδ)) (freeNorm_nonneg _ _ _)

end Kpz.ThermalTransport.GibbsLimit
