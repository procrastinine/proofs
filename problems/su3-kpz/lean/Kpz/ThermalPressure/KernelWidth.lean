import Kpz.ThermalPressure.KernelBound

/-!
# The bound for rectangular rows, uniformly in the width

The spin of a rectangular register is at most proportional to its width.
Combined with the metric bound at conjugate rapidities, this makes the
overlap kernels of all rectangular rows grow at most like one fixed power
of the width divided by the distance to the edge of the strip.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d a s : ℕ} [NeZero d]

lemma generator_norm (R : RectangleModule ι d a s) (ha : a ≤ d) : ‖flatten R.X‖ ≤ s + a := by
  have hc : ‖flatten R.centered‖ = halfWidth a s := by
    have h := R.centered_quadratic ha
    apply scalar_square_norm
    · rw [Matrix.IsHermitian,flatten_adjoint,twoPoint_adjoint h]
    · rw [← map_mul,h.square,map_smul,map_one]
    · unfold halfWidth; positivity
  have hx : R.X = R.centered + (((s:ℂ)-a)/2) • 1 := by
    rw [RectangleModule.centered,sub_add_cancel]
  have hn : ‖((s:ℂ)-a)/2‖ ≤ ((s:ℝ)+a)/2 := by
    rw [norm_div,Complex.norm_ofNat]
    have := norm_sub_le (s:ℂ) a
    rw [Complex.norm_natCast,Complex.norm_natCast] at this
    linarith
  rw [hx,map_add,map_smul,map_one]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_one,mul_one,hc]
  unfold halfWidth
  linarith

lemma action_norm (R : RectangleModule ι d a s) (ha : a ≤ d) (hs : 1 ≤ s) (q : Mat (Fin d)) :
    ‖R.action q‖ ≤ Scatter.spinFactor d * s * ‖q‖ := by
  refine (norm_contract _ _).trans ?_
  rw [Fintype.card_fin]
  have h : ((s:ℝ)+a) ≤ (1+d)*(s:ℝ) := by
    have h₁ : (a:ℝ) ≤ d := by exact_mod_cast ha
    have h₂ : 1 ≤ (s:ℝ) := by exact_mod_cast hs
    nlinarith
  exact (mul_le_mul_of_nonneg_left ((generator_norm R ha).trans h) (by positivity)).trans_eq
    (by unfold Scatter.spinFactor; ring)

end

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {i : RowIndex d}

lemma register_act {a s : ℕ} (R : RectangleModule ι d a s) (ha : a ≤ d) (v : Fin n → ℝ) :
    (unitScale (R.aux S hS ha)).act v = (Real.sqrt 2 : ℂ) • R.action (S.V.act v) := by
  simp only [LaxFamily.Rep.act,map_sum,map_smul,Finset.smul_sum]
  refine sum_congr rfl fun b _ => ?_
  change (v b:ℂ) • ((Real.sqrt 2 : ℝ) : ℂ) • R.action (S.V.T b) = _
  rw [smul_comm]

/-- The register charge of a rectangle grows at most linearly in its width. -/
lemma register_norm (R : RectangleModule ι d (i.1.val+1) (i.2+1)) (v : Fin n → ℝ) :
    ‖(unitScale (R.aux S hS (rank_bound i))).act v‖ ≤
      Real.sqrt 2 * Scatter.spinFactor d * ‖S.V.act v‖ * Fusion.width i := by
  rw [register_act,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have h := action_norm R (rank_bound i) (Nat.succ_pos _) (S.V.act v)
  refine (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Fusion.width]
  push_cast
  ring

lemma spread_le {s c k : ℕ} (hc : c ≤ k) (hs : 1 ≤ s) {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1/2) :
    spread s c y ≤ (3*(s/(1-2*y))^2)^k := by
  have h₀ : 0 < 1-2*y := by linarith
  have h₁ : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h₂ : (1:ℝ) ≤ s/(1-2*y) := by rw [one_le_div h₀]; linarith
  have h₃ : (s:ℝ)*(s+1)/(1-2*y) + 1 ≤ 3*(s/(1-2*y))^2 := by
    have h₄ : (s:ℝ)*(s+1)/(1-2*y) ≤ 2*(s/(1-2*y))^2 := by
      rw [div_pow,← mul_div_assoc,div_le_div_iff₀ h₀ (by positivity)]
      have h₅ : (s:ℝ)*(s+1) * (1-2*y) ≤ 2*s^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ (s:ℝ)) hy]
      calc
        _ = ((s:ℝ)*(s+1) * (1-2*y)) * (1-2*y) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h₅ h₀.le
    nlinarith
  have h₆ : 1 ≤ (s:ℝ)*(s+1)/(1-2*y) + 1 :=
    le_add_of_nonneg_left (div_nonneg (by positivity) h₀.le)
  exact (pow_le_pow_right₀ h₆ hc).trans (pow_le_pow_left₀ (by linarith) h₃ k)

/-- The overlap kernel of two transported spins of one rectangular row. -/
theorem rectangle_bound (R : RectangleModule ι d (i.1.val+1) (i.2+1)) {m : ℕ} [NeZero m]
    {c : Flows} (hc : Periodic.width c + 1 ≤ m)
    (g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1)
    {v w : Fin n → ℝ} (hv : v ≠ 0) (hw : w ≠ 0)
    {X : ℝ → g.PhysicalCut (cellSpin ((spin hS D).act v) m)}
    {Y : ℝ → g.PhysicalCut (cellSpin ((spin hS D).act w) m)}
    (hx : ∀ u, Realizes (cellGate (rowGate (rectangleRow hS D R) u) m)
      ((unitScale (R.aux S hS (rank_bound i))).act v) (X u))
    (hy : ∀ u, Realizes (cellGate (rowGate (rectangleRow hS D R) u) m)
      ((unitScale (R.aux S hS (rank_bound i))).act w) (Y u))
    (F : StripKernel (fun x y => ⟪(X x).transported,(Y y).transported⟫_ℂ))
    {z : ℂ} (hz : z ∈ strip) :
    ‖F.K (conj z) z‖ ≤ (3^d * 2 * Scatter.spinFactor d^2 * ‖S.V.act v‖ * ‖S.V.act w‖) *
      (Fusion.width i/(1-2*|z.im|))^(2*d+2) := by
  have hp := spin_positive hS D
  have hzi : |z.im| < 1/2 := hz
  have h₀ : 0 < 1-2*|z.im| := by linarith
  have hi : (1:ℝ) ≤ Fusion.width i := by
    rw [Fusion.width]; exact_mod_cast Nat.succ_pos _
  have hb := spin_bound (matches_chart R D hS (rank_bound i) (rank_bound site))
    (phases R D hS (rank_bound i) (rank_bound site))
    (matches_chart R R hS (rank_bound i) (rank_bound i))
    (phases R R hS (rank_bound i) (rank_bound i)) (at_zero R hS (rank_bound i))
    (wide_chart (heights R R hS (rank_bound i) (rank_bound i)))
    (rectangle_reflective hS D R) (spin_count hS) (register_positive hS R) hp hc g
    ((spin hS D).act_ne_zero hp v hv) ((spin hS D).act_ne_zero hp w hw) hx hy F hz
  have hs : (((i.2+1:ℕ):ℝ)) = Fusion.width i := by rw [Fusion.width]; push_cast; rfl
  have hf := spread_le (axis_count d (i.1.val+1) (i.1.val+1)) (Nat.succ_pos i.2) (abs_nonneg z.im) hzi
  rw [hs] at hf
  have h₁ := register_norm hS R v
  have h₂ := register_norm hS R w
  have hr : 0 ≤ Real.sqrt 2 * Scatter.spinFactor d := by unfold Scatter.spinFactor; positivity
  have hq : Fusion.width i ≤ Fusion.width i/(1-2*|z.im|) := by
    rw [le_div_iff₀ h₀]
    nlinarith [abs_nonneg z.im]
  refine hb.trans ?_
  calc
    _ ≤ (3*(Fusion.width i/(1-2*|z.im|))^2)^d *
        ((Real.sqrt 2 * Scatter.spinFactor d * ‖S.V.act v‖ * (Fusion.width i/(1-2*|z.im|))) *
          (Real.sqrt 2 * Scatter.spinFactor d * ‖S.V.act w‖ * (Fusion.width i/(1-2*|z.im|)))) := by
      refine mul_le_mul hf ?_ (by positivity) (by positivity)
      refine mul_le_mul (h₁.trans ?_) (h₂.trans ?_) (norm_nonneg _) (by positivity)
      · exact mul_le_mul_of_nonneg_left hq (by positivity)
      · exact mul_le_mul_of_nonneg_left hq (by positivity)
    _ = 3^d * (Real.sqrt 2)^2 * Scatter.spinFactor d^2 * ‖S.V.act v‖ * ‖S.V.act w‖ *
        (Fusion.width i/(1-2*|z.im|))^(2*d+2) := by ring
    _ = _ := by rw [Real.sq_sqrt (by norm_num)]

end Kpz.ThermalPressure.Kernel
