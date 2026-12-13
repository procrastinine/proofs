module

public import Squeezing.WeakAxisMinimumEllipse
public import Squeezing.ProductCostAttainment

@[expose] public section

/-!
# Stability of the optimal collective readout

An axis chosen to minimize the ideal variance is asymptotically
optimal for the graph. The comparison is relative to the true
cost, even when its denominator is arbitrarily small.
-/

noncomputable section
namespace Squeezing.WeakAxis
namespace Minimum
open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime PairNoise
  GraphCost Parity GraphSpin.Angle
open Velocity (translate translate_sub translate_smul)
open Filter
open scoped Topology InnerProductSpace

variable {n : ℕ → ℕ} {H : ∀ k, Op (n k+2)} {a δ t z : ℕ → ℝ}
  {κ c b : ℝ}


variable {N m : ℕ} {ρ : Op N} {s u v ε : ℝ}

def axisCost (ρ : Op N) (u v : ℝ) := noiseAxis ρ u v / magnetization ρ^2

theorem axisCost_eq (h : Centered ρ) (u v : ℝ) :
    axisCost ρ u v = (secondY ρ*u^2 + 2*cross ρ*u*v + v^2) / magnetization ρ^2 := by
  rw [axisCost,noiseAxis_eq h,ellipse,spinDet]
  ring

theorem axis_witness (h : Centered ρ) (hp : magnetization ρ ≠ 0) (hu : u^2+v^2=1) :
    Witness ρ (axisCost ρ u v) := by
  rw [h.plane,axisCost_eq h,div_mul_cancel₀ _ (pow_ne_zero _ hp)]
  exact ⟨hp,u,v,hu,le_rfl⟩

theorem axis_attained (h : Centered ρ) (hp : magnetization ρ ≠ 0) :
    ∃ u v, u^2+v^2=1 ∧ axisCost ρ u v = cost ρ := by
  obtain ⟨_,u,v,hu,hv⟩ := h.plane.mp
    (Homogeneous.Direction.attained (Homogeneous.positive_of_signal hp))
  refine ⟨u,v,hu,le_antisymm ?_ (Homogeneous.Direction.cost_le (axis_witness h hp hu))⟩
  rw [axisCost_eq h]
  exact (div_le_iff₀ (sq_pos_of_ne_zero hp)).mpr hv

def IdealAxis (m : ℕ) (s u v : ℝ) : Prop :=
  u^2+v^2=1 ∧ ∀ x y : ℝ, x^2+y^2=1 → idealNoise m s u v ≤ idealNoise m s x y

theorem ideal_axis (m : ℕ) (s : ℝ) : ∃ u v, IdealAxis m s u v := by
  have hc : Continuous (fun x : ℝ×ℝ => idealNoise m s x.1 x.2) := by
    unfold idealNoise ellipse
    fun_prop
  obtain ⟨x,hx,hm⟩ := ProductCost.circle.exists_isMinOn
    ⟨(1,0),by norm_num⟩ hc.continuousOn
  exact ⟨x.1,x.2,hx,fun a b h => hm (show (a,b) ∈ {x : ℝ×ℝ | x.1^2+x.2^2=1} from h)⟩

theorem stable_axis (h : Centered ρ) (hp : magnetization ρ ≠ 0) (hε : 0 < ε)
    (he : ∀ u v, |noiseAxis ρ u v-idealNoise m s u v| ≤ ε/(2+ε)*idealNoise m s u v)
    (hi : IdealAxis m s u v) :
    cost ρ ≤ axisCost ρ u v ∧ axisCost ρ u v ≤ (1+ε)*cost ρ := by
  refine ⟨Homogeneous.Direction.cost_le (axis_witness h hp hi.1),?_⟩
  obtain ⟨x,y,hx,hv⟩ := axis_attained h hp
  rw [←hv,axisCost,axisCost,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ (1+ε/(2+ε))*idealNoise m s u v := by
      linarith only [(abs_le.mp (he u v)).2]
    _ ≤ (1+ε/(2+ε))*idealNoise m s x y :=
      mul_le_mul_of_nonneg_left (hi.2 x y hx) (by positivity)
    _ = (1+ε)*((1-ε/(2+ε))*idealNoise m s x y) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp (he x y)).1]) (by positivity)

theorem Protocol.uniform_axis (p : Protocol n H a δ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ τ, admissible (H k) (a k) τ → ∀ u v, IdealAxis (n k) (a k*τ/2) u v →
      cost (quench (H k) τ) ≤ axisCost (quench (H k) τ) u v ∧
      axisCost (quench (H k) τ) u v ≤ (1+ε)*cost (quench (H k) τ) := by
  filter_upwards [p.readout,p.uniform_ellipse (by positivity : 0 < ε/(2+ε))]
    with k hr he τ hτ u v hi
  apply stable_axis (hr _ hτ.1).compare.centered hτ.2.2 hε _ hi
  intro x y
  rw [idealNoise_eq]
  exact he _ hτ.1 hτ.2.1 x y

end Minimum
end Squeezing.WeakAxis
