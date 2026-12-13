module

public import Squeezing.LayerWeights

@[expose] public section

/-!
# A Gaussian approximation for every measured charge

Multiplication by an integrating factor turns the finite integration
by parts error into a bound on the whole profile. The estimate includes
a Gaussian envelope. In particular it can be summed in the growing
spin basis without a local central limit theorem.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open Filter Dimer
open scoped Topology

variable {n : ℕ} {A B c C H α β : ℝ}

theorem gaussian_ode {f g : ℝ → ℝ} (hf : ∀ q, HasDerivAt f (g q) q)
    (hH : 0 ≤ H) (hA : c ≤ A)
    (he : ∀ q, |g q + (2*A*q)*f q| ≤ H*Real.exp (-c*q^2)) (q : ℝ) :
    |f q - f 0 * Real.exp (-A*q^2)| ≤ H*|q| * Real.exp (-c*q^2) := by
  let F t := f t * Real.exp (A*t^2)
  let G t := (g t + (2*A*t)*f t) * Real.exp (A*t^2)
  have hd (t : ℝ) : HasDerivAt F (G t) t := by
    convert! (hf t).mul ((((hasDerivAt_id' t).pow 2).const_mul A).exp) using 1
    unfold G
    simp only [Pi.pow_apply]
    ring
  let I := Set.Icc (-|q|) |q|
  have hb (t : ℝ) (ht : t ∈ I) : ‖G t‖ ≤ H*Real.exp ((A-c)*q^2) := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ht) 2
    rw [sq_abs,sq_abs] at hs
    rw [Real.norm_eq_abs]
    unfold G
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    apply (mul_le_mul_of_nonneg_right (he _) (Real.exp_pos _).le).trans
    rw [mul_assoc,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hH
    rw [Real.exp_le_exp]
    have := sub_nonneg.mpr hA
    linear_combination (A-c)*hs
  have h₀ : 0 ∈ I := abs_le.mp (by rw [abs_zero]; exact abs_nonneg _)
  have hq : q ∈ I := abs_le.mp le_rfl
  have hm := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) hb h₀ hq
  simp only [F,Real.norm_eq_abs,sub_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,
    Real.exp_zero,mul_one] at hm
  have hx : f q - f 0 * Real.exp (-A*q^2) =
      (f q * Real.exp (A*q^2) - f 0)*Real.exp (-A*q^2) := by
    rw [sub_mul,mul_assoc,←Real.exp_add,show A*q^2 + -A*q^2 = 0 by ring,Real.exp_zero,mul_one]
  rw [hx,abs_mul,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le).trans_eq
  rw [mul_right_comm H,mul_assoc,←Real.exp_add]
  ring_nf

theorem rate_error (hA : c ≤ A) (hB : c ≤ B) (q : ℝ) :
    |Real.exp (-A*q^2)-Real.exp (-B*q^2)| ≤ |A-B| * q^2 * Real.exp (-c*q^2) := by
  have hu {a b : ℝ} (ha : c ≤ a) :
      Real.exp (-a*q^2)-Real.exp (-b*q^2) ≤ |a-b| * q^2*Real.exp (-c*q^2) := by
    have he : Real.exp (-a*q^2)-Real.exp (-b*q^2) =
        (1-Real.exp ((a-b)*q^2))*Real.exp (-a*q^2) := by
      rw [sub_mul,one_mul,←Real.exp_add]
      ring_nf
    rw [he]
    apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
    · linarith only [Real.add_one_le_exp ((a-b)*q^2),
        mul_le_mul_of_nonneg_right (neg_le_abs (a-b)) (sq_nonneg q)]
    rw [Real.exp_le_exp]
    linear_combination q^2*ha
  exact abs_sub_le_iff.mpr ⟨hu hA,by rw [abs_sub_comm A B]; exact hu hB⟩

theorem absorb_square (hc : 0 < c) (q : ℝ) :
    (1+q^2)*Real.exp (-c*q^2) ≤ (1+2/c)*Real.exp (-(c/2)*q^2) := by
  have ha : 1+q^2 ≤ (1+2/c)*Real.exp (c*q^2/2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    field_simp
    nlinarith [sq_nonneg (c*q)]
  apply (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans_eq
  rw [mul_assoc,←Real.exp_add]
  ring_nf

namespace Form

variable (F : Form)

def theta (κ α : ℝ) := α*F.effective κ α/2

def coefficient (C : ℝ) := C*|F.b| * F.lip C

def error (n : ℕ) (κ c C α β : ℝ) :=
  (F.coefficient C*step n + |F.theta κ α - F.theta κ β|) * (1+2/F.rate c)

theorem theta_lower (κ : ℝ) (hc : 0 < c) (hl : c ≤ α) :
    F.rate c ≤ F.theta κ α := by
  have ha := hc.trans_le hl
  have hp := F.lower_pos
  rw [rate,theta]
  linear_combination (α/2)*F.effective_ge κ ha.le + (F.lower/2)*hl + (F.lower/2)*ha.le

theorem theta_continuous (κ : ℝ) (hβ : 0 < β) : ContinuousAt (F.theta κ) β :=
  (continuousAt_id.mul (F.effective_continuous κ hβ.le)).div_const 2

theorem coefficient_nonneg (hC : 0 < C) : 0 ≤ F.coefficient C :=
  mul_nonneg (mul_nonneg hC.le (abs_nonneg _)) (F.lip_pos hC).le

theorem error_nonneg (hn : 0 < n) (κ : ℝ) (hc : 0 < c) (hC : 0 < C) (α β : ℝ) :
    0 ≤ F.error n κ c C α β := by
  have := F.coefficient_nonneg hC
  have := F.rate_pos hc
  have := step_pos hn
  unfold error
  positivity

theorem error_zero (κ c C : ℝ) (hβ : 0 < β) {U : ℕ → ℝ} (hU : Tendsto U atTop (𝓝 β)) :
    Tendsto (fun n => F.error n κ c C (U n) β) atTop (𝓝 0) := by
  have ht := ((F.theta_continuous κ hβ).tendsto.comp hU).sub_const (F.theta κ β)
  have he := ((step_zero.const_mul (F.coefficient C)).add ht.abs).mul_const (1+2/F.rate c)
  rw [mul_zero,sub_self,abs_zero,add_zero,zero_mul] at he
  exact he

theorem approximate (hn : 0 < n) (κ : ℝ) (hc : 0 < c) (hl : c ≤ α)
    (hu : α ≤ C) (hβ : c ≤ β) (q : ℝ) :
    |F.w n κ α q - F.w n κ α 0 * Real.exp (-(F.theta κ β)*q^2)| ≤
      F.error n κ c C α β * Real.exp (-(F.rate c/2)*q^2) := by
  have hh := F.coefficient_nonneg (hc.trans_le (hl.trans hu))
  have ha := F.theta_lower κ hc hl
  have hb := F.theta_lower κ hc hβ
  have hs := step_pos hn
  have hq := gaussian_ode (F.has_dw n κ α) (mul_nonneg hh hs.le) ha
    (fun t => by
      rw [theta,show 2*(α*F.effective κ α/2) = α*F.effective κ α by ring]
      exact F.differential hn κ hc hl hu t) q
  have h₁ := F.w_one n κ (hc.le.trans hl) 0
  have h₂ := F.w_pos n κ α 0
  apply (abs_sub_le _ (F.w n κ α 0 * Real.exp (-(F.theta κ α)*q^2)) _).trans
  rw [←mul_sub,abs_mul,abs_of_pos h₂,error]
  apply le_trans (add_le_add hq (mul_le_mul h₁ (rate_error ha hb q) (abs_nonneg _) zero_le_one))
  rw [mul_assoc _ (1+2/F.rate c)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (absorb_square (F.rate_pos hc) q) (by positivity))
  have hu' : |q| ≤ 1+q^2 := by nlinarith [sq_nonneg (|q|-1),sq_abs q]
  linear_combination F.coefficient C*step n*Real.exp (-(F.rate c)*q^2)*hu' +
    Real.exp (-(F.rate c)*q^2)*abs_nonneg (F.theta κ α - F.theta κ β)

end Form
end Squeezing.Layer.Thermal
