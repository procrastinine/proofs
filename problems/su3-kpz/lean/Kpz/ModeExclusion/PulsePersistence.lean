import Kpz.ModeExclusion.PulseMotion

/-!
# Persistence in trace norm at the physical order of limits

For every fixed positive time in scaled units, first refine the lattice
with M macroscopic cells held fixed. Then let M tend to infinity. The
scalar displacement vanishes against every bounded test, uniformly over
the unit ball.
-/
noncomputable section
open Filter Topology MeasureTheory Real Set
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.LaxFamily
open scoped NNReal ENNReal

namespace Kpz.ModeExclusion.Quantum

variable {d n k m : ℕ} {S : Kpz.LaxFamily.Setting n d}
    {N b v ε δ C H B t s : ℝ} {c : Cutoff} {J : ℕ}

open Kpz.ModeExclusion.Poisson Kpz.Fibre
open RectangleModule Kpz.Rows Kpz.Setting
set_option maxRecDepth 4096
variable [NeZero d] [NeZero (d-1)] {hS : IsDefiningSU S}
  {a b₀ : ℕ} {hb : UniformBounds c d B} {hs : 4 < s}

open Microscopic
variable {P w L M : ℕ}


def testFactor (S : Kpz.LaxFamily.Setting n d) (B t C u : ℝ) : ℝ :=
  let W := 2*stackFactor S B t + 8*C + 64*n*S.V.cT*u
  2^32 * (4*u) * triangleFactor S * √W + W

set_option maxHeartbeats 500000 in
lemma physical_bound (ha₁ : 1 ≤ a) (ha : a < d)
    (hN : a < 2*L) (hM : 1 ≤ M)
    (hm : √M ≤ 2^32*s^32)
    (hc : ‖witness hS ha₁ ha L M‖ ≤ C)
    (hd : displacement hS hb hs L t (witness hS ha₁ ha L M) ≤
        (2*stackFactor S B t + 8*‖witness hS ha₁ ha L M‖)/s)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hk : 1 ≤ k) (hk₁ : (k:ℝ) ≤ L^2/(r^2)⁻¹) (hk₂ : (L:ℝ)^2/k ≤ 4*(r^2)⁻¹)
    (h : ∀ i, Component hS hb hs L t k i) :
    let Y := witness hS ha₁ ha L M
    ‖observe d (U ((L:ℝ)^3*t) Y-Y)‖ ≤
      8*r*(n*S.V.cT+C) + testFactor S B t C (r^2)⁻¹/s := by
  intro Y
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  let R := exteriorRectangle ha.le (2*L-a)
  let Z := smoothWitness hS ha ha₁ L M k
  let W := 2*stackFactor S B t + 8*C + 64*n*S.V.cT*(r^2)⁻¹
  have hd' : displacement hS hb hs L t Y ≤ (2*stackFactor S B t + 8*C)/s :=
    hd.trans (div_le_div_of_nonneg_right (by linarith only [hc]) (by positivity))
  obtain ⟨T,hT,hT₁,hT₂,hT₃,hT₄,hT₅⟩ :=
    fixed_word hS hb hs hL hk₂ hd' (X:=spinCut hS R ha.le ha₁ 0)
      (Y:=fun i => sitePulse (S.V.T i) k)
      (fun i => (h i).auxiliary ha ha₁ (by omega))
      (fun i => (h i).site k)
  have hm₀ : (k:ℝ) ≤ L^2 := hk₁.trans (div_le_self (by positivity)
    (one_le_inv₀ (by positivity : 0 < r^2) |>.mpr (pow_le_one₀ hr.le hr')))
  rw [div_inv_eq_mul,mul_comm] at hk₁
  have hx := smooth_close hS ha ha₁ hN hM hr.le hk hk₁
  have hy := move_smooth hS ha ha₁ (Regular.dynamics_multiplicative (swapBond d) ((L:ℝ)^3*t))
    hT₁ (fun i x => (swapBond d).U_Sh _ i x) hT₂ hs hN hM hm hm₀ hk₂ (W:=W) hT₄ hT₅
  refine (displacement_compare (Regular.dynamics (swapBond d) ((L:ℝ)^3*t)) hT Z Y).trans ?_
  rw [testFactor,add_assoc,add_div]
  refine add_le_add ?_ (add_le_add hy hT₃)
  refine (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [←mul_assoc,←mul_assoc]
  norm_num
  exact mul_le_mul_of_nonneg_left (add_le_add_right hc _) (by positivity)

omit [NeZero (d-1)] in
lemma witness_bound (hS : IsDefiningSU S) (ha₁ : 1 ≤ a) (ha : a < d) :
    ∀ᶠ p in spatialLimit, ‖witness hS ha₁ ha p.2 p.1‖ ≤ |exchangeSigma d a| + 1 := by
  have h := static_size hS ha₁ ha
  have h' : (exchangeSigma d a)^2 < (|exchangeSigma d a| + 1)^2 := by
    nlinarith [sq_abs (exchangeSigma d a),abs_nonneg (exchangeSigma d a)]
  filter_upwards [h.eventually (gt_mem_nhds h')] with p hp
  exact le_of_sq_le_sq (le_of_lt hp) (by positivity)

lemma ordered_lengths (a : ℕ) : ∀ᶠ p in spatialLimit, a < 2*p.2 ∧ 1 ≤ p.1 := by
  rw [spatialLimit,eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 1] with M hM
  filter_upwards [eventually_gt_atTop a] with N hN
  exact ⟨by omega,hM⟩

theorem trace_persistence (hS : IsDefiningSU S) (hP : S.h = swapM)
    (hb : UniformBounds c d B) (ht : 0 < t) (ha₁ : 1 ≤ a) (ha : a < d) :
    Tendsto (fun p : ℕ × ℕ =>
      let Y := witness hS ha₁ ha p.2 p.1
      ‖observe d (U ((p.2:ℝ)^3*t) Y-Y)‖) spatialLimit (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let C := |exchangeSigma d a| + 1
  let A := n*S.V.cT+C
  have h₀ := S.cV_pos
  have hA : 0 < A := by dsimp only [A,C];positivity
  let r := min 1 (ε/(16*A))
  have hr : 0 < r := lt_min one_pos (by positivity)
  have hr' : r ≤ 1 := min_le_left _ _
  have hu : 1 ≤ (r^2)⁻¹ := (one_le_inv₀ (by positivity)).mpr (pow_le_one₀ hr.le hr')
  let D := testFactor S B t C (r^2)⁻¹
  filter_upwards [ordered_lengths a,witness_bound hS ha₁ ha,
    simultaneous hS hP hb ht ha₁ ha hu (2*D/ε+1)] with p hp hc hs
  obtain ⟨s,hs,hD,hm,hd,k,hk,hk₁,hk₂,h⟩ := hs
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  refine (physical_bound ha₁ ha hp.1 hp.2 hm hc hd hr hr' hk hk₁ hk₂ h).trans_lt ?_
  change 8*r*A + D/s < ε
  have h₁ : r*(16*A) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h₂ : D/s < ε/2 := by
    rw [div_lt_iff₀ (by positivity)]
    have h₃ := (div_lt_iff₀ he).mp (lt_of_lt_of_le (lt_add_one (2*D/ε)) hD)
    linarith
  linarith

end Kpz.ModeExclusion.Quantum
