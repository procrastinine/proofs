import Kpz.ThermalTransport.OutsideMark

/-!
# Uniform exterior estimate for a single bond

The only error independent of the reciprocal square of the auxiliary
spin is the tail for a single marked block. Its rate is uniform in the
mark's position and the ambient interval.
-/

noncomputable section
open Matrix Kpz.Setting Kpz.Rows Kpz.Rows.Finite Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.GibbsLimit
open Auxiliary Renewal

variable {d n m s p i j l r k : ℕ} [NeZero d] {η : Bond d} {β C z δ : ℝ}
    {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {R : Gate α d}
    {X : Obs d n} {u : Mark} {q : One d} (g : GibbsLimit η β)

def scaleCurrent (q : One d) := (Real.sqrt (g.susceptibility q))⁻¹

theorem scaleCurrent_nonneg (q : One d) : 0 ≤ g.scaleCurrent q :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

def exteriorCost (q : One d) (m k s : ℕ) (C : ℝ) (p : ℕ) :=
  g.scaleCurrent q * (C * ((1+k+m:ℕ):ℝ)^p / (s:ℝ)^2)

theorem exteriorCost_nonneg (q : One d) (m k s : ℕ) (hC : 0 ≤ C) (p : ℕ) :
    0 ≤ g.exteriorCost q m k s C p :=
  mul_nonneg (g.scaleCurrent_nonneg _) (by positivity)

omit [Nonempty α] in
theorem exterior_register (h : OutsideBound η β q R s C p) (hC : 0 ≤ C) (hm : 1 ≤ m)
    (hk : Mark.width u ≤ k) (hs : C * ((1+k+m:ℕ):ℝ)^p ≤ s) :
    ‖contract (Mark.matrix η β u)
      (swept (R.pow m) (padL d 0 (Mark.width u) (Mark.left u) 2 (g.testBond q)))‖ ≤
      g.exteriorCost q m k s C p := by
  have hb : C * ((1+Mark.width u+m:ℕ):ℝ)^p ≤ C * ((1+k+m:ℕ):ℝ)^p := by gcongr
  change ‖contract _ (swept _ (padL _ _ _ _ _ ((g.scaleCurrent q:ℂ) • η.jcur2 q)))‖ ≤ _
  rw [swept,map_smul,map_smul,Matrix.mul_smul,Matrix.smul_mul,map_smul,norm_smul,
    Complex.norm_of_nonneg (g.scaleCurrent_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((h m hm u (hb.trans hs)).trans
    (div_le_div_of_nonneg_right hb (sq_nonneg _))) (g.scaleCurrent_nonneg _)

theorem exterior_lag (S : Scale (Z η β)) (hsym : CurrentSymmetry η q R) (h : OutsideBound η β q R s C p)
    (hC : 0 ≤ C) (hm : 1 ≤ m) (hs : C * ((1+k+m:ℕ):ℝ)^p ≤ s)
    (hn : l+r+2 = n) (hx : Within X i j) (hj : j ≤ n)
    (hd : j+k ≤ l ∨ l+k ≤ i) (hz : 1 < z) (hδ : 0 ≤ δ)
    (ht : ∑ u ∈ fitting l r, chance (law η β S) l r u * z^Mark.width u ≤ z^k * δ^2) :
    ‖gibbs (η.HZ 0 n) β (Xᴴ * (R.pow m).TcU
      (padL d 0 n l 2 (g.testBond q)))‖ ≤
      freeNorm η β X * (2*((k:ℝ)+1)*g.exteriorCost q m k s C p +
        δ*‖g.testBond q‖) := by
  have hM := g.exteriorCost_nonneg q m k s hC p
  refine (mark_bound S hn X _ hM hz hδ ht ?_).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ((sweep_op _ _).trans (Experiment.norm_padL_le (by omega) _ _)) hδ))
        (freeNorm_nonneg _ _ _))
  intro u hu hk
  rcases hd with ha|ha
  · exact right_mark hn hu hk hx ha _ (g.exterior_register h hC hm hk hs)
  · refine ⟨0,(freeNorm_op _ _ _).trans (norm_zero.trans_le hM),?_⟩
    rw [left_mark g hsym m hn hu hk hx ha hj,Matrix.mul_zero,Matrix.mul_zero,ntr_zero]

end Kpz.ThermalTransport.GibbsLimit
