module

public import Squeezing.DiffuseCurvature

@[expose] public section

/-!
# Uniform control of the pressure response on both sides of the transition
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

theorem squared_gap (hm : Ordered u m) (hu : 2 < u) (hb : u ≤ B)
    (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    tiltCost B * pressure u x + (x^2-m^2)^2 ≤ tiltCost B * pressure u m := by
  let f (s : ℝ) := tiltCost B * pressure u s + (s^2-m^2)^2
  have h (s) : HasDerivAt f
      (tiltCost B * (u*(Real.tanh (u*s)-2*s)) + 4*s*(s^2-m^2)) s := by
    convert! ((pressure_derivative u s).const_mul (tiltCost B)).add
      ((((hasDerivAt_id' s).pow 2).sub_const (m^2)).pow 2) using 1
    norm_num
    ring
  suffices h' : f x ≤ f m by exact h'.trans_eq (by simp [f])
  rcases le_total x m with hxm|hmx
  · have hg : StrictMonoOn f (Set.Icc 0 m) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · exact fun s _ => (h s).continuousAt.continuousWithinAt
      intro s hs
      rw [interior_Icc] at hs
      rw [(h s).deriv]
      exact (ordered_response hm hu hb hs.1 (hs.2.trans hm.bound).le).1 hs.2
    exact hg.monotoneOn ⟨hx,hxm⟩ ⟨hm.radius.le,le_rfl⟩ hxm
  have hg : StrictAntiOn f (Set.Icc m (1/2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun s _ => (h s).continuousAt.continuousWithinAt
    intro s hs
    rw [interior_Icc] at hs
    rw [(h s).deriv]
    exact (ordered_response hm hu hb (hm.radius.trans hs.1) hs.2.le).2 hs.1
  exact hg.antitoneOn ⟨le_rfl,hm.bound.le⟩ ⟨hmx,hx'⟩ hmx

theorem stability (hm : Phase u m) (hb : u ≤ B) (a : ℝ) :
    ∃ w, Support w (u+a) (pressure u m + a*m^2 + tiltCost B*a^2) := by
  rcases hm with hm|⟨_,hu,rfl⟩
  · refine ⟨u,?_⟩
    have hu : 2 < u := (Phase.ordered_iff (Or.inl hm)).mp hm.radius
    intro x hx
    apply le_of_mul_le_mul_left _ (tiltCost_pos B)
    have hg := squared_gap hm hu hb hx.1 hx.2
    linarith only [hg,sq_nonneg (x^2-m^2-tiltCost B*a),sq_nonneg (x^2-m^2),
      sq_nonneg (tiltCost B*a)]
  refine ⟨2,?_⟩
  intro x hx
  have hh := near_critical (show u+a ≤ 2+a by linarith only [hu]) x hx
  rw [show pressure u 0 = Real.log 2 by simp [pressure]]
  linarith only [hh,mul_le_mul_of_nonneg_right (tiltCost_one B) (sq_nonneg a),sq_nonneg a]

theorem tanh_lower (hx : 0 ≤ x) : x-x^3/3 ≤ Real.tanh x := by
  let f (s : ℝ) := Real.tanh s - s + s^3/3
  have h (s) : HasDerivAt f (1/Real.cosh s^2 - 1 + s^2) s := by
    convert! ((tanh_derivative s).sub (hasDerivAt_id' s)).add
      (((hasDerivAt_id' s).pow 3).div_const 3) using 1
    norm_num
  have ha : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun s _ => (h s).continuousAt.continuousWithinAt
    intro s hs
    rw [interior_Ici,Set.mem_Ioi] at hs
    rw [(h s).deriv]
    have ht : Real.tanh s < s := by
      rcases le_or_gt s 1 with hi|hi
      · linarith only [tanh_upper hs.le hi,pow_pos hs 3]
      exact (Real.tanh_lt_one s).trans hi
    have hp := tanh_increasing hs
    rw [Real.tanh_zero] at hp
    have hh := lt_of_lt_of_le (pow_lt_pow_left₀ ht hp.le (by decide : 2≠0)) le_rfl
    have hc := Real.cosh_pos s
    have he : 1/Real.cosh s ^ 2 = 1 - Real.tanh s ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh,div_pow]
      field_simp
      linarith only [Real.cosh_sq_sub_sinh_sq s]
    linarith only [hh,he]
  have hh := ha.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp [f] at hh
  linarith only [hh]


theorem phase_size (hm : Phase u m) (hb : u ≤ B) :
    m^2 ≤ max 0 (u-2) ∧ max 0 (u-2) ≤ B^3 * m^2 := by
  rcases hm with hm|⟨_,hu,rfl⟩
  · have hu := (Phase.ordered_iff (Or.inl hm)).mp hm.radius
    have hp := hm.radius
    have hv := hm.positive
    rw [max_eq_right (sub_nonneg.mpr hu.le)]
    constructor
    · rcases le_or_gt (u*m) 1 with hi|hi
      · apply le_of_mul_le_mul_right _ hp
        have hq := tanh_upper (mul_pos hv hp).le hi
        rw [hm.stationary] at hq
        have hg := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hu.le 3) (pow_pos hp 3).le
        linarith only [hq,hg,pow_pos hp 3]
      have hd := slope_decreasing (Set.mem_Ioi.mpr zero_lt_one)
        (Set.mem_Ioi.mpr (mul_pos hv hp)) hi
      rw [hm.slope_eq,Layer.Thermal.slope,div_one,div_lt_iff₀ hv] at hd
      have hq := mul_le_mul_of_nonneg_right (tanh_upper zero_le_one le_rfl) hv.le
      linarith only [hd,hq,pow_le_pow_left₀ hp.le hm.bound.le 2]
    apply le_of_mul_le_mul_right _ hp
    have hq := tanh_lower (mul_pos hv hp).le
    rw [hm.stationary] at hq
    have hg := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.le hb 3) (pow_pos hp 3).le
    linarith only [hq,hg,pow_pos (mul_pos hv hp) 3]
  rw [max_eq_left (sub_nonpos.mpr hu)]
  simp

end Squeezing.DiffuseSpin
