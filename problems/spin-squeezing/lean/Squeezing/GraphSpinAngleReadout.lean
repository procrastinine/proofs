module

public import Squeezing.GraphSpinAngleAverage
public import Squeezing.GraphSpinAngleCutoff

@[expose] public section

/-!
# Accuracy of the two measured spin components
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
variable {S q a b : ℝ} {d i j k l N : ℕ}

open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture GraphEnergy
  GraphDynamics Mixed Velocity GraphCost
open scoped InnerProductSpace
open GibbsSymmetry
variable {p : Parameters} {K T : Op N} {x z : Mat N} {r c : ℝ}
variable {m f : ℕ} {α γ : ℝ} {y : Space N}
local notation "g" => generator K p.J x z
local notation "r₀" => GraphEnergy.cost x x z
local notation "F" => restrict g m
local notation "E" => error x z

def coefficient (p : Parameters) (a : ℝ) :=
  (3*localScale p+1) + (1+2*(1+|a|))*radialScale p

theorem coefficient_pos (p : Parameters) (a : ℝ) : 0 < coefficient p a := by
  have := localScale_pos p
  have := radialScale_pos p
  unfold coefficient
  positivity

theorem radius_x (h : Admissible p K x z) (hm : retained p N m) (a t : ℝ) :
    ‖radial N (propagator F t (jx N (initial N a t)))-
      propagator F t (jx N (initial N a t))‖ ≤ radialScale p*r₀ := by
  have hi : Below 0 (initial N a t) := initial_sector N a t
  have hu := restore_radius h hm (hi.invariant (spin_invariant N).1) t
  have hs := slope_pos N
  have hr := radialScale_pos p
  have hk := GraphEnergy.cost_pos x x z
  have he : slope N * ‖jx N (initial N a t)‖ ≤ 1 := by
    have hy := (jx N).le_opNorm (initial N a t)
    rw [initial_norm,mul_one] at hy
    linarith only [slope_small N,mul_le_mul_of_nonneg_left (hy.trans (jx_norm N)) hs.le]
  exact hu.trans ((mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le) hk.le) he (by positivity)
    (by positivity)).trans_eq (by ring))

theorem radial_cost (x z : Mat N) (hn : 0 < N) :
    GraphEnergy.cost x x z*slope N*Real.sqrt N ≤ 2*error x z := by
  have hs := Real.sqrt_pos_of_pos (show (0:ℝ) < N from Nat.cast_pos.mpr hn)
  apply le_trans _ (mul_le_mul_of_nonneg_left (error_min x z) (by norm_num : (0:ℝ) ≤ 2))
  rw [←mul_div_assoc,le_div_iff₀ hs,mul_assoc _ (Real.sqrt N),←sq,Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (slope_small N) (GraphEnergy.cost_pos x x z).le]

theorem radius_y (h : Admissible p K x z) (hm : retained p N m) (a t : ℝ) :
    ‖radial N (propagator F t (jy N (initial N a t)))-
      propagator F t (jy N (initial N a t))‖ ≤ |t| * (2*(1+|a|)*radialScale p*E) := by
  have hi : Below 0 (initial N a t) := initial_sector N a t
  have hu := restore_radius h hm (hi.invariant (spin_invariant N).2.1) t
  have hs := slope_pos N
  have hr := radialScale_pos p
  have hk := GraphEnergy.cost_pos x x z
  have he := error_nonneg x z
  have ht : min 1 |t| * (1+|t| * |a|) ≤ |t| * (1+|a|) := by
    linarith only [min_le_right 1 |t|,mul_le_mul_of_nonneg_right (min_le_left 1 |t|)
      (show 0 ≤ |t| * |a| by positivity)]
  apply hu.trans
  calc
    _ ≤ min 1 |t| * radialScale p*r₀*(slope N*((1+|t| * |a|)*Real.sqrt N)) := by
      gcongr
      exact initial_transverse h.size a t
    _ = (min 1 |t| * (1+|t| * |a|)) * (r₀*slope N*Real.sqrt N) * radialScale p := by ring
    _ ≤ (|t| * (1+|a|)) * (2*E) * radialScale p :=
      mul_le_mul_of_nonneg_right (mul_le_mul ht (radial_cost x z h.size)
        (by positivity) (by positivity)) hr.le
    _ = _ := by ring

theorem finite (h : Admissible p K x z) (hn : 32 ≤ N) (hm : retained p N m)
    (hb : Barrier F m f α γ r) (he : (N:ℝ)*escape N f r₀ p.formScale r ≤ E) (a : ℝ) :
    Accuracy p a (coefficient p a) K x z := by
  have hd (t : ℝ) := deviation_pair h hn hm (initial_sector N a t) (initial_norm N a t)
    (initial_charge N a t) t
  have hr := radialScale_pos p
  have hk := GraphEnergy.cost_pos x x z
  have he₀ := error_nonneg x z
  have hl := localScale_pos p
  constructor
  · intro t ht
    refine (translated h hb he (spin_invariant N).1 (jx_norm N) a t).trans ?_
    have h₁ := (hd t).1
    change ‖deviation F t (jx N) (initial N a t)‖ ≤ |t| * (3*localScale p*E) at h₁
    rw [deviation_eq] at h₁
    have hx := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ (radius_x h hm a t))
    rw [abs_of_nonneg ht] at hx ⊢
    apply (add_le_add hx (le_refl _)).trans
    unfold coefficient
    linarith only [hk,show 0 ≤ localScale p*r₀ by positivity,
      show 0 ≤ (1+|a|)*radialScale p*r₀ by positivity,
      show 0 ≤ (1+2*(1+|a|))*radialScale p*t*E by positivity]
  intro t _
  unfold Action
  refine (translated h hb he (spin_invariant N).2.1
    (transverse_norm N 1 0 (by norm_num)) a t).trans ?_
  have h₁ := (hd t).2
  change ‖deviation F t (jy N) (initial N a t)‖ ≤ |t| * (3*localScale p*E) at h₁
  rw [deviation_eq] at h₁
  have hY := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ (radius_y h hm a t))
  apply (add_le_add hY (le_refl _)).trans
  unfold coefficient
  linarith only [show 0 ≤ |t| * radialScale p*E by positivity]

end Squeezing.GraphSpin.Angle
