module

public import Squeezing.DiffuseCorrespondence

@[expose] public section

/-!
# A finite quartic estimate including the critical point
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
open Layer.Thermal Velocity.Pointer
variable {u v x b : ℝ} {T : Mat N}

theorem tanh_upper (hx : 0 ≤ x) (hu : x ≤ 1) : Real.tanh x ≤ x - x^3/6 := by
  let f (s : ℝ) := Real.tanh s - s + s^3/6
  have h (s) : HasDerivAt f (1/Real.cosh s^2 - 1 + s^2/2) s := by
    convert! ((tanh_derivative s).sub (hasDerivAt_id' s)).add
      (((hasDerivAt_id' s).pow 3).div_const 6) using 1
    norm_num
    ring
  have ha : StrictAntiOn f (Set.Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun s _ => (h s).continuousAt.continuousWithinAt
    intro s hs
    rw [interior_Icc] at hs
    rw [(h s).deriv]
    have ht := Real.self_lt_sinh_iff.mpr hs.1
    have hv : s^2 < Real.sinh s^2 := by gcongr;exact hs.1.le
    have hw : s^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hs.1.le hs.2.le 2
    have hc := Real.cosh_pos s
    have hc' : 1 / Real.cosh s^2 < 1-s^2/2 := by
      rw [div_lt_iff₀ (by positivity)]
      have hs' : 1+s^2 < Real.cosh s^2 := by linarith only [Real.cosh_sq_sub_sinh_sq s,hv]
      have hh := mul_lt_mul_of_pos_left hs' (show 0 < 1-s^2/2 by linarith only [hw])
      nlinarith only [hh,mul_le_mul_of_nonneg_right hw (sq_nonneg s)]
    linarith only [hc']
  have hh := ha.antitoneOn (Set.left_mem_Icc.mpr zero_le_one) ⟨hx,hu⟩ hx
  simp [f] at hh
  linarith only [hh]

theorem critical_quartic (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    pressure 2 x + x^4/2 ≤ Real.log 2 := by
  let f (s : ℝ) := pressure 2 s + s^4/2
  have h (s) : HasDerivAt f (2*(Real.tanh (2*s)-2*s)+2*s^3) s := by
    convert! (pressure_derivative 2 s).add (((hasDerivAt_id' s).pow 4).div_const 2) using 1
    norm_num
    ring
  have ha : StrictAntiOn f (Set.Icc 0 (1/2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun s _ => (h s).continuousAt.continuousWithinAt
    intro s hs
    rw [interior_Icc] at hs
    rw [(h s).deriv]
    have hp := hs.1
    linarith only [tanh_upper (show 0 ≤ 2*s by positivity) (by linarith only [hs.2]),
      pow_pos hp 3]
  have hh := ha.antitoneOn (Set.left_mem_Icc.mpr (by norm_num)) ⟨hx,hu⟩ hx
  exact hh.trans_eq (by simp [f,pressure])

theorem near_critical (hu : u ≤ 2+x) :
    Support 2 u (Real.log 2 + x^2/2) := by
  intro s hs
  have hx := mul_le_mul_of_nonneg_right hu (sq_nonneg s)
  linarith only [critical_quartic hs.1 hs.2,hx,sq_nonneg (s^2-x)]

end Squeezing.DiffuseSpin
