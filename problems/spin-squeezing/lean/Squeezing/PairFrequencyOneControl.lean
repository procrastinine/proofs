module

public import Squeezing.PairFrequencyOneFieldBounds
public import Squeezing.PairFrequencyOnePositive
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

/-!
# A bound independent of the charge field

For a kernel f with decay x⁻⁽ᵐ⁺¹⁾ in the squared frequency, the
integrand v f(v²+y) decays as v⁻⁽²ᵐ⁺¹⁾, uniformly over all y ≥ 0.
This applies to the response for γ < 1 and to both its derivatives
throughout 0 < γ < 2.
-/

noncomputable section
namespace Squeezing.PairNoise.Frequency.One
open Filter MeasureTheory Set
open scoped Topology

structure Controlled (f : ℝ → ℝ) (m : ℕ) : Prop where
  cont : ∀ x, 0 < x → ContinuousAt f x
  bounded : ∀ x, 0 < x → |f x| ≤ 10
  tail : ∀ x, 0 < x → |f x| ≤ 10/x^(m+1)

theorem F_control : Controlled F 0 := by
  refine ⟨fun _ hx => (F_deriv hx).continuousAt,fun _ hx => (F_bound hx).trans (by norm_num),?_⟩
  intro x hx
  simpa only [Nat.zero_add,pow_one] using
    (F_tail hx).trans (div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 10) hx.le)

theorem F₁_control : Controlled F₁ 1 := by
  refine ⟨fun _ hx => (F₁_deriv hx).continuousAt,fun _ hx => (F₁_bound hx).trans (by norm_num),?_⟩
  exact fun x hx => (F₁_tail hx).trans (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg x))

theorem F₂_control : Controlled F₂ 1 := by
  refine ⟨?_,fun _ hx => (F₂_bound hx).trans (by norm_num),fun _ hx => F₂_tail hx⟩
  intro x hx
  let G := fun v => (5*numerator (Real.sqrt v)-Real.sqrt v*numerator₁ (Real.sqrt v))/
    (4*Real.sqrt v^7)
  have hc : ContinuousAt G x := by unfold G numerator numerator₁; fun_prop (disch := positivity)
  apply hc.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx] with v hv
  exact ite_eq_right hv.ne'

def integrand (f : ℝ → ℝ) (γ y x : ℝ) := x^(1/γ:ℝ)*f ((x^(1/γ:ℝ))^2+y)

def decay (m : ℕ) (γ : ℝ) := -(1/γ*((2*m+1:ℕ):ℝ))

namespace Controlled

variable {m : ℕ} {f : ℝ → ℝ} {v x y γ : ℝ}

theorem at_infty (h : Controlled f m) : Tendsto f atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun x => 10/x^(m+1))
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.norm_eq_abs]
    exact h.tail x hx
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop (Nat.succ_ne_zero m))

theorem uniform_shift (h : Controlled f m) (hv : 0 < v) :
    UniformContinuous (fun y : ℝ => f (v+|y|)) := by
  have hc : Continuous (fun y : ℝ => f (v+|y|)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (h.cont _ (add_pos_of_pos_of_nonneg hv (abs_nonneg y))).comp
      (f := fun y => v+|y|) (by fun_prop)
  apply hc.uniformContinuous_of_tendsto_cocompact (x := 0)
  have ht : Tendsto (fun y : ℝ => |y|) (cocompact ℝ) atTop := by
    exact (tendsto_norm_cocompact_atTop (E:=ℝ)).congr (fun y => Real.norm_eq_abs y)
  have hh : Tendsto (fun y : ℝ => v+|y|) (cocompact ℝ) atTop :=
    tendsto_atTop_mono (fun y => le_add_of_nonneg_left hv.le) ht
  exact h.at_infty.comp hh

theorem large (h : Controlled f m) (hv : 0 < v) (hy : 0 ≤ y) :
    |v*f (v^2+y)| ≤ 10/v^(2*m+1) := by
  rw [abs_mul,abs_of_pos hv]
  have hf := (h.tail _ (by positivity : 0 < v^2+y)).trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (sq_nonneg v) (le_add_of_nonneg_right hy) (m+1)))
  apply (mul_le_mul_of_nonneg_left hf hv.le).trans
  rw [← pow_mul,show 2*(m+1) = 2*m+1+1 by omega,pow_succ]
  exact le_of_eq (by field_simp)

theorem small (h : Controlled f m) (hv : 0 < v) (hy : 0 ≤ y) :
    |v*f (v^2+y)| ≤ 10 := by
  rcases le_total v 1 with h'|h'
  · rw [abs_mul,abs_of_pos hv]
    exact (mul_le_of_le_one_left (abs_nonneg _) h').trans (h.bounded _ (by positivity))
  exact (h.large hv hy).trans (div_le_self (by norm_num) (one_le_pow₀ h'))

theorem shape_envelope (h : Controlled f m) (hγ : 0 < γ) (hu : γ < 2*m+1) (hy : 0 ≤ y) :
    Envelope (integrand f γ y) (majorant 10 0 (decay m γ)) := by
  have he : decay m γ < -1 := by
    unfold decay
    push_cast
    rw [neg_lt_neg_iff,one_div,←div_eq_inv_mul,lt_div_iff₀ hγ]
    linarith
  apply envelope (by norm_num) (by norm_num) le_rfl he
  · intro x hx
    have ht := (Real.continuous_rpow_const (by positivity : 0 ≤ 1/γ)).continuousAt (x := x)
    exact ht.mul ((h.cont _ (by positivity : 0 < (x^(1/γ:ℝ))^2+y)).comp
      (f := fun x => (x^(1/γ:ℝ))^2+y) ((ht.pow 2).add continuousAt_const))
  · intro x hx
    rw [Real.rpow_zero,mul_one]
    exact h.small (Real.rpow_pos_of_pos hx _) hy
  intro x hx
  rw [decay,Real.rpow_neg hx.le,Real.rpow_mul_natCast hx.le,←div_eq_mul_inv]
  exact h.large (Real.rpow_pos_of_pos hx _) hy

end Controlled

end Squeezing.PairNoise.Frequency.One
