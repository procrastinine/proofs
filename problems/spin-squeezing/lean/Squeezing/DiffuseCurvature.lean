module

public import Squeezing.DiffuseFlatness

@[expose] public section

/-!
# Uniform curvature in the square of the ordered radius
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}
open MixedNoise GraphEnergy.Thermal
variable {B : Op N}
variable {n : ℕ → ℕ} {ρ : ∀ i, Op (n i)} {r s e : ℕ → ℝ}
open GraphDynamics GraphEnergy.MeanField
variable {P : ∀ i, Mat (n i)} {c Jz β : ℝ}
open Layer.Thermal
open Velocity.Pointer hiding slope
variable {u v x b : ℝ} {T : Mat N}

theorem hyperbolic_gap (hx : 0 < x) :
    x + x^3/2 < Real.sinh x*Real.cosh x := by
  let f (y : ℝ) := Real.sinh y * Real.cosh y - y - y^3/2
  have h (y) : HasDerivAt f (Real.cosh y ^ 2 + Real.sinh y ^ 2 - 1 - 3*y^2/2) y := by
    convert! (((Real.hasDerivAt_sinh y).mul (Real.hasDerivAt_cosh y)).sub
      (hasDerivAt_id' y)).sub (((hasDerivAt_id' y).pow 3).div_const 2) using 1
    norm_num
    ring
  have ha : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun s _ => (h s).continuousAt.continuousWithinAt
    intro s hs
    rw [interior_Ici,Set.mem_Ioi] at hs
    rw [(h s).deriv]
    have ht := Real.self_lt_sinh_iff.mpr hs
    have hv : s^2 < Real.sinh s^2 := by gcongr
    linarith only [hv,Real.cosh_sq_sub_sinh_sq s,sq_nonneg s]
  have hh := ha (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  simp [f] at hh
  linarith only [hh]

def tiltCost (B : ℝ) := 4 * Real.cosh B ^ 2

theorem tiltCost_one (B : ℝ) : 1 ≤ tiltCost B := by
  unfold tiltCost
  nlinarith only [Real.one_le_cosh B]

theorem tiltCost_pos (B : ℝ) : 0 < tiltCost B := zero_lt_one.trans_le (tiltCost_one B)

theorem slope_gain {B : ℝ} (hb : 0 < B) :
    StrictAntiOn (fun y => tiltCost B * slope y + y^2) (Set.Ioc 0 B) := by
  let f (y : ℝ) := tiltCost B * slope y + y^2
  have h (y) (hy : 0 < y) : HasDerivAt f
      (tiltCost B * ((y-Real.sinh y*Real.cosh y)/(y*Real.cosh y)^2)+2*y) y := by
    convert! ((slope_derivative hy).const_mul (tiltCost B)).add ((hasDerivAt_id' y).pow 2) using 1
    norm_num
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · exact fun s hs => (h s hs.1).continuousAt.continuousWithinAt
  intro s hs
  have hs' : s ∈ Set.Ioc 0 B := interior_subset hs
  change deriv f s < 0
  rw [(h s hs'.1).deriv,←mul_div_assoc,←lt_neg_iff_add_neg]
  have hp := hs'.1
  have ht : Real.cosh s ≤ Real.cosh B := Real.cosh_strictMonoOn.monotoneOn hp.le hb.le hs'.2
  have hcs := Real.cosh_pos s
  have hcB := Real.cosh_pos B
  rw [div_lt_iff₀ (by positivity)]
  unfold tiltCost
  have hq := mul_lt_mul_of_pos_left (hyperbolic_gap hp) (sq_pos_of_pos hcB)
  linarith only [hq,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcs.le ht 2) (pow_pos hp 3).le]

variable {B m : ℝ}

theorem ordered_response (hm : Ordered u m) (hu : 2 < u) (hb : u ≤ B)
    (hx : 0 < x) (hx' : x ≤ 1/2) :
    let g := tiltCost B * (u*(Real.tanh (u*x)-2*x)) + 4*x*(x^2-m^2)
    (x < m → 0 < g) ∧ (m < x → g < 0) := by
  have hp := hm.positive
  have hv := hm.radius
  have hg := slope_gain (hp.trans_le hb)
  have hi : u*x ∈ Set.Ioc 0 B :=
    ⟨mul_pos hp hx,(mul_le_of_le_one_right hp.le (by linarith only [hx'] : x ≤ 1)).trans hb⟩
  have hj : u*m ∈ Set.Ioc 0 B :=
    ⟨mul_pos hp hv,(mul_le_of_le_one_right hp.le (by linarith only [hm.bound] : m ≤ 1)).trans hb⟩
  have hs : 4 ≤ u^4 := by
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hu.le 4
    norm_num at he
    linarith only [he]
  have hv' : slope (u*x)*(u*x) = Real.tanh (u*x) := div_mul_cancel₀ _ (by positivity)
  have hm' : slope (u*m)*u = 2 := by rw [hm.slope_eq,div_mul_cancel₀ _ hp.ne']
  constructor
  · intro h
    have hw := hg hi hj (mul_lt_mul_of_pos_left h hp)
    have hd := mul_lt_mul_of_pos_left hw (show 0 < u^2*x by positivity)
    have ht := mul_le_mul_of_nonneg_right hs
      (mul_nonneg hx.le (sub_nonneg.mpr (pow_le_pow_left₀ hx.le h.le 2)))
    linarith only [hd,ht,congrArg (fun y => tiltCost B * u * y) hv',
      congrArg (fun y => tiltCost B * u * x * y) hm']
  intro h
  have hw := hg hj hi (mul_lt_mul_of_pos_left h hp)
  have hd := mul_lt_mul_of_pos_left hw (show 0 < u^2*x by positivity)
  have ht := mul_le_mul_of_nonneg_right hs
    (mul_nonneg hx.le (sub_nonneg.mpr (pow_le_pow_left₀ hv.le h.le 2)))
  linarith only [hd,ht,congrArg (fun y => tiltCost B * u * y) hv',
    congrArg (fun y => tiltCost B * u * x * y) hm']

end Squeezing.DiffuseSpin
