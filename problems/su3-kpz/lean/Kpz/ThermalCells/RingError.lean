import Kpz.ThermalCells.RingPair
import Kpz.ThermalCells.Cluster
import Kpz.ThermalState.Clustering
import Kpz.ThermalTransport.Momentum

/-!
# Summing the error outside a space-time window

The cut represents each displacement on a ring exactly once.
The omitted displacements are large enough to leave both a
time buffer and a summable exponential in distance.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting Kpz.Singlet
open Kpz.Rows Kpz.ThermalState Kpz.ThermalTransport
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.Yangian.Periodic

variable {d n m o r : ℕ} [NeZero d] {h : Two d} {hh : hᴴ = h} {β t : ℝ}

namespace Comparison

variable (D : Comparison hh β) {f : One d} (G : GibbsLimit (openBond hh) β f)

def rate := Real.exp (Real.log D.ρ / 64)

lemma rate_positive : 0 < D.rate := Real.exp_pos _

lemma rate_lt : D.rate < 1 := by
  rw [rate,Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (Real.log_neg D.rate_pos D.upper) (by norm_num)

lemma rate_pow : D.rate^64 = D.ρ := by
  rw [rate,← Real.exp_nat_mul]
  norm_num
  rw [show (64:ℝ)*(Real.log D.ρ / 64) = Real.log D.ρ by ring,Real.exp_log D.rate_pos]

lemma floor_rate (n : ℕ) : D.ρ^(n/64) ≤ D.ρ⁻¹ * D.rate^n := by
  rw [← div_eq_inv_mul,le_div_iff₀ D.rate_pos,← pow_succ,← D.rate_pow,← pow_mul]
  exact pow_le_pow_of_le_one D.rate_positive.le D.rate_lt.le (by omega)

def insideCost (X W : Two d) := 2*((4+3*D.C)*‖toCfg X‖*‖toCfg W‖)

def outsideCost (X W : Two d) := (2+D.B.coeff)*‖toCfg X‖*‖toCfg W‖*D.ρ⁻¹

lemma inside_nonneg (X W : Two d) : 0 ≤ D.insideCost X W := by
  have := D.nonneg
  unfold insideCost
  positivity

lemma outside_nonneg (X W : Two d) : 0 ≤ D.outsideCost X W := by
  have := D.B.coeff_pos
  have := D.rate_pos
  unfold outsideCost
  positivity

lemma bound_omitted (X W : Two d) (hx : Xᴴ = X)
    (hn : 64 ≤ n) {x : ℤ} (ho : x ∉ univ.map (separation n))
    (ht : 0 ≤ t) (hv : speedFor D.K*t ≤ (n/64:ℕ)) :
    ‖G.bondPair X W t x‖ ≤ D.outsideCost X W * D.ρ^(n/64) * D.rate^x.natAbs := by
  have := outside ho
  have hr := D.rate_pos
  have hc := D.B.coeff_pos
  refine (D.distant G X W hx x (r:=n/64+x.natAbs/64) (by omega) ht
    (hv.trans (Nat.cast_le.mpr (by omega)))).trans ?_
  rw [pow_add,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (D.floor_rate x.natAbs) (by positivity)).trans_eq ?_
  unfold outsideCost
  ring

lemma truncate_sum {F : ℤ → ℂ} {C a : ℝ} (s : Finset ℤ)
    (hf : Summable F) (hc : 0 ≤ C) (ha : 0 ≤ a) (hl : a < 1)
    (hbound : ∀ x ∉ s, ‖F x‖ ≤ C * a^x.natAbs) :
    ‖(∑' x, F x) - ∑ x ∈ s, F x‖ ≤ C * geomMass a := by
  let A : Set ℤ := (↑s)ᶜ
  have hg := (geom_summable ha hl).mul_left C
  rw [← hf.sum_add_tsum_compl (s:=s),add_sub_cancel_left,geomMass,← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm (hf.subtype (fun x => x ∈ A)).norm).trans ?_
  refine ((hf.subtype (fun x => x ∈ A)).norm.tsum_le_tsum ?_
    (hg.subtype (fun x => x ∈ A))).trans ?_
  · exact fun x => hbound x.val x.property
  · exact Summable.tsum_subtype_le (fun x : ℤ => C * a^x.natAbs) A
      (fun x => mul_nonneg hc (pow_nonneg ha _)) hg

/-- All displacements outside a full set of representatives. -/
theorem remainder (X W : Two d) (hx : Xᴴ = X) (hn : 64 ≤ n)
    (ht : 0 ≤ t) (hv : speedFor D.K*t ≤ (n/64:ℕ)) :
    ‖(∑' x, G.bondPair X W t x) -
      ∑ x ∈ univ.map (separation n), G.bondPair X W t x‖ ≤
      D.outsideCost X W * D.ρ^(n/64) * geomMass D.rate := by
  have hf : Summable (G.bondPair X W t) := (G.equilibrium.summable_corr
    (G.embed_local (bondDensity X)) (G.embed_local (bondDensity W)) t).of_norm
  exact truncate_sum _ hf (mul_nonneg (D.outside_nonneg X W) (pow_nonneg D.rate_pos.le _))
    D.rate_positive.le D.rate_lt (fun _ ho => D.bound_omitted G X W hx hn ho ht hv)

end Comparison
end Kpz.Yangian.Periodic
