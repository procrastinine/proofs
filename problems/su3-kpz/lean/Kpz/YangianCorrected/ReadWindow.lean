import Kpz.YangianCorrected.SpinSensor
import Kpz.YangianCorrected.ReadingAlgebra

/-!
# Measurements in a window of the chain

Passing to the quotient turns each conjugated physical observable into
its exact rotation. Any entry recovered by the spin representation thus
belongs to the algebra controlled by the measurements.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Profile.Scatter (hs_smul hs_mul_left hs_mul_right hs_adjoint hs_sub)
open scoped Matrix.Norms.L2Operator Kronecker IsMulCommutative
namespace Kpz.Yangian.Corrected
open Fundamental Strings
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι ω : Type} [Fintype ω] [DecidableEq ω] {S J : Triple (Mat ω)}
  {D : ι → Mat ω} {b : Bool}

theorem Spin.Reads.on_turn (hr : Spin.Reads S D b) {Q : Type 1} [Ring Q] [Algebra ℂ Q]
    (A : Spin.Atlas S) (t : Turn Q) (R : Subalgebra ℂ Q) {Y : Matrix ω ω Q} (hY : Y*t.act A = 1)
    (hm : ∀ i x y, (Y*(Turn.constant (D i) : Matrix ω ω Q)*t.act A) x y ∈ R) :
    if b then ∀ i j k l, t.r i j*t.r k l ∈ R else ∀ i j, t.r i j ∈ R := by
  have h : t.act A*(A.action (sharp t.matrix)).map t.entries.val = 1 := by
    rw [Turn.act,← Matrix.map_mul,A.right t.matrix_det]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have he := left_inv_eq_right_inv hY h
  have h' (i : ι) (x y : ω) : Spin.readAt A t.matrix (D i) x y ∈ R.comap t.entries.val := by
    change t.entries.val (Spin.readAt A t.matrix (D i) x y) ∈ R
    change ((Spin.readAt A t.matrix (D i)).map t.entries.val) x y ∈ R
    rw [Spin.readAt,Matrix.map_mul,Matrix.map_mul,← he,t.constant_val]
    exact hm i x y
  have hh := hr A t.matrix (R.comap t.entries.val) t.matrix_det h'
  cases b <;> exact hh

namespace Probe.Reading
variable {K C : ℝ} {h : ℕ} {I : Type 1} {P R : I → Probe K h} (r : Reading P R)
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

theorem measured {M : Matrix ω ω (tame R)} {X : ∀ t, PairM (P t).α ω}
    (he : ∀ t x y, member R t (M x y) = r.extend t (blocks (X t) x y))
    {a : ℝ} (ha : ∀ t, ‖X t‖ ≤ a)
    (hn : ∀ t, normalizedHS ⁅X t,auxHom (P t).α ω (P t).F⁆ ≤ r.size t)
    (x y : ω) : reduce R false (M x y) ∈ r.algebra := by
  refine ⟨M x y,⟨fun t => blocks (X t) x y,|a|+Real.sqrt (Fintype.card ω),by positivity,fun t => ?_⟩,rfl⟩
  refine ⟨he t x y,(blocks_norm _ _ _).trans ((ha t).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))),?_⟩
  rw [← blocks_lie]
  refine (blocks_hs _ _ _).trans (mul_le_mul (le_add_of_nonneg_left (abs_nonneg _))
    ((hn t).trans (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (R t).load_nonneg)))
    (normalizedHS_nonneg _) (by positivity))

theorem window {W : StringAtlas S J} (hC : 0 ≤ C) (hK : 0 ≤ K) (hr : Spin.Reads S D b)
    {U : ∀ t, PairM (R t).α ω}
    (hU : ∀ t, W.Follows (R t).G C (C*((R t).δ*(R t).δ^h)) (U t))
    (uU : ∀ t, U t*(U t)ᴴ = 1 ∧ (U t)ᴴ*U t = 1)
    {X : ∀ t, ι → PairM (P t).α ω}
    (he : ∀ t i x y, blocks ((U t)ᴴ*siteHom (R t).α ω (D i)*U t) x y =
      r.extend t (blocks (X t i) x y))
    (ha : ∀ t i, ‖X t i‖ ≤ ‖D i‖)
    (hn : ∀ t i, normalizedHS ⁅X t i,auxHom (P t).α ω (P t).F⁆ ≤ r.size t) :
    if b then ∀ i j k l, rotation R false hK 0 i j*rotation R false hK 0 k l ∈ r.algebra
    else ∀ i j, rotation R false hK 0 i j ∈ r.algebra := by
  obtain ⟨Y,hY,cY⟩ := StringAtlas.window_class hC hK hU
  have hY : Represents Y U := hY
  obtain ⟨Y',hY',l,-⟩ := hY.inverse (fun t => (uU t).1) (fun t => (uU t).2)
  have hl : Y'.map (reduce R false)*(turn R false hK).act W.atlas = 1 := by
    rw [← cY false,← Matrix.map_mul,l]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  refine hr.on_turn W.atlas (turn R false hK) r.algebra hl (fun i x y => ?_)
  let M := Y'*(Turn.constant (D i) : Matrix ω ω (tame R))*Y
  have hc : M.map (reduce R false) = Y'.map (reduce R false)*Turn.constant (D i)*(turn R false hK).act W.atlas := by
    rw [Matrix.map_mul,Matrix.map_mul,constant_map,cY false]
  rw [← hc,Matrix.map_apply]
  refine r.measured (M:=M) (X:=fun t => X t i) ?_ (fun t => ha t i) (fun t => hn t i) x y
  intro t u v
  have hm : M.map (member R t) = blocks ((U t)ᴴ*siteHom (R t).α ω (D i)*U t) := by
    rw [Matrix.map_mul,Matrix.map_mul,constant_map,hY' t,hY t,map_mul,map_mul,blocks_site]
  exact (congrFun (congrFun hm u) v).trans (he t i u v)

end Probe.Reading
end Kpz.Yangian.Corrected
