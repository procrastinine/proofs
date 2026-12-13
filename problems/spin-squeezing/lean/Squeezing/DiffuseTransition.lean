module

public import Squeezing.DiffuseFineWindow

@[expose] public section

/-!
# A quantitative expansion at the thermal transition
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
variable {B m a : ℝ}
open HybridGibbs

theorem tanh_fifth (hx : 0 ≤ x) : Real.tanh x ≤ x-x^3/3+2*x^5/15 := by
  let f (s : ℝ) := s - s^3/3 + 2*s^5/15 - Real.tanh s
  have h (s) : HasDerivAt f (1-s^2+2*s^4/3-1/Real.cosh s^2) s := by
    convert! (((hasDerivAt_id' s).sub (((hasDerivAt_id' s).pow 3).div_const 3)).add
      ((((hasDerivAt_id' s).pow 5).const_mul 2).div_const 15)).sub (tanh_derivative s) using 1
    ring
  have ha : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun s _ => (h s).continuousAt.continuousWithinAt
    · exact fun s _ => (h s).differentiableAt.differentiableWithinAt
    intro s hs
    rw [interior_Ici,Set.mem_Ioi] at hs
    rw [(h s).deriv]
    have hc := Real.cosh_pos s
    have he : 1/Real.cosh s ^ 2 = 1 - Real.tanh s ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh,div_pow]
      field_simp
      linarith only [Real.cosh_sq_sub_sinh_sq s]
    linarith only [he,sq_nonneg (Real.tanh s-s),mul_le_mul_of_nonneg_left (tanh_lower hs.le) hs.le]
  have hh := ha (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp [f] at hh
  linarith only [hh]

def transitionCost (u : ℝ) := (u^2+2*u+4)/2+u^5/5

theorem phase_tangent (hm : Phase u m) :
    |4*m^2 - 3/2*max 0 (u-2)| ≤ transitionCost u * (max 0 (u-2))^2 := by
  have hu := hm.positive
  have hs := (phase_size hm le_rfl).1
  rcases hm with hm|⟨_,hq,rfl⟩
  · have hr := hm.radius
    have he := (Phase.ordered_iff (Or.inl hm)).mp hr
    rw [max_eq_right (sub_nonneg.mpr he.le)] at hs ⊢
    have hx := tanh_lower (mul_pos hu hr).le
    have hy := tanh_fifth (mul_pos hu hr).le
    rw [hm.stationary] at hx hy
    have hl : u-2 ≤ u^3*m^2/3 := by
      apply le_of_mul_le_mul_right _ hr
      linarith only [hx]
    have hh : u^3*m^2/3 ≤ u-2+2*u^5*m^4/15 := by
      apply le_of_mul_le_mul_right _ hr
      linarith only [hy]
    have hp : 0 < u-2 := sub_pos.mpr he
    have h₁ : (u^3-8)*m^2 ≤ (u^2+2*u+4)*(u-2)^2 := by
      linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (u^2+2*u+4)*(u-2))]
    have h₂ : u^5*m^4 ≤ u^5*(u-2)^2 := by
      rw [show 4=2*2 by rfl,pow_mul]
      gcongr
    unfold transitionCost
    rw [abs_le]
    constructor
    · linarith only [hl,h₁,mul_nonneg (pow_pos hu 5).le (sq_nonneg (u-2))]
    linarith only [hh,h₂,mul_nonneg (show 0 ≤ u^3-8 by
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he.le 3]) (sq_nonneg m),
      mul_nonneg (by positivity : 0 ≤ u^2+2*u+4) (sq_nonneg (u-2))]
  rw [max_eq_left (sub_nonpos.mpr hq)]
  norm_num

theorem transition_continuous : Continuous transitionCost := by unfold transitionCost; fun_prop

end Squeezing.DiffuseSpin
