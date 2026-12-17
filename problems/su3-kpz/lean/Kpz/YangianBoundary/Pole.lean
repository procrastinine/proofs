import Kpz.YangianBoundary.Variation
import Kpz.YangianEnergy.Scalar

/-!
# The normalized rational phase at infinity

Dividing a shifted phase by its value at the origin removes its
constant rotation. The exact remainder is a multiple of the
spectral variable times two resolvents.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open scoped ContDiff

namespace Pole

variable {x : ℝ} (hx : x ≠ 0)

def resolvent (x u t : ℝ) : ℂ := ((u:ℂ) + Complex.I/2*x - t)⁻¹

include hx

lemma denom (u t : ℝ) : (u:ℂ) + Complex.I/2*x - t ≠ 0 := by
  have h := phase_num hx (u-t)
  rw [Complex.ofReal_sub] at h
  exact (show (u:ℂ) + Complex.I/2*x - t = (u:ℂ) - t + Complex.I/2*x by ring).symm ▸ h

lemma smooth (u : ℝ) : ContDiff ℝ ∞ (resolvent x u) :=
  (contDiff_const.sub Complex.ofRealCLM.contDiff).inv (denom hx u)

lemma derivative (u t : ℝ) :
    HasDerivAt (resolvent x u) ((resolvent x u t)^2) t := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  refine ((h.const_sub ((u:ℂ)+Complex.I/2*x)).inv (denom hx u t)).congr_deriv ?_
  simp [resolvent,inv_pow,div_eq_mul_inv]

lemma higher (u t : ℝ) (n : ℕ) :
    iteratedDeriv n (resolvent x u) t =
      (n.factorial:ℂ) * (resolvent x u t)^(n+1) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,funext ih]
    erw [(((derivative hx u t).pow (n+1)).const_mul
      (n.factorial:ℂ)).deriv]
    rw [Nat.factorial_succ,Nat.cast_mul, Nat.add_sub_cancel,pow_succ _ (n+1),pow_succ _ n]
    ring

omit hx in
lemma scaled (x : ℝ) :
    Tendsto (fun u : ℝ => (u:ℂ)*resolvent x u 0) atTop (𝓝 1) := by
  have h : Tendsto (fun u : ℝ => (u:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have ht := ((h.const_mul (Complex.I/2*x)).const_add 1).inv₀ (by simp)
  rw [mul_zero,add_zero,inv_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have hn : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [resolvent,Complex.ofReal_zero,sub_zero,
    show 1 + Complex.I/2*x*(u:ℂ)⁻¹ = ((u:ℂ)+Complex.I/2*x)/(u:ℂ) by field_simp,
    inv_div,div_eq_mul_inv]

omit hx in
lemma small (x : ℝ) :
    Tendsto (fun u : ℝ => resolvent x u 0) atTop (𝓝 0) := by
  have h : Tendsto (fun u : ℝ => (u:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have ht := h.mul (scaled x)
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hu.ne' : (u:ℂ) ≠ 0),one_mul]

def first (x u t : ℝ) := (-Complex.I*x*resolvent (-x) u 0) * resolvent x u t

lemma smooth_first (u : ℝ) : ContDiff ℝ ∞ (first x u) :=
  contDiff_const.mul (smooth hx u)

lemma balance (u t : ℝ) :
    star (phase x (-u)) * phase x (t-u) = 1 + (t:ℂ) * first x u t := by
  rw [eq_inv_of_mul_eq_one_left (phase_unit hx (-u)),phase,phase,first,resolvent,resolvent,
    Complex.ofReal_neg,Complex.ofReal_neg,Complex.ofReal_sub, Complex.ofReal_zero,sub_zero]
  rw [show -(u:ℂ)+Complex.I/2*x = -((u:ℂ)+Complex.I/2*(-x:ℂ)) by ring,
    show (t:ℂ)-u-Complex.I/2*x = -((u:ℂ)+Complex.I/2*x-t) by ring]
  have h := denom hx u t
  have k := denom (neg_ne_zero.mpr hx) u 0
  rw [Complex.ofReal_zero,sub_zero,Complex.ofReal_neg] at k
  rw [inv_div,div_neg,div_neg,neg_mul_neg]
  let a := (u:ℂ)+Complex.I/2*(-x:ℂ)
  let b := (u:ℂ)+Complex.I/2*x-t
  let c := -(u:ℂ)-Complex.I/2*x
  let d := (t:ℂ)-u+Complex.I/2*x
  change c/a * (d/b) = 1 + (t:ℂ)*(-Complex.I*x*a⁻¹*b⁻¹)
  have ha : a ≠ 0 := k
  have hb : b ≠ 0 := h
  rw [div_mul_div_comm,show c*d = (a*b)+(t:ℂ)*(-Complex.I*x) by unfold a b c d; ring,
    add_div,div_self (mul_ne_zero ha hb),div_eq_mul_inv,mul_inv]
  ring

lemma scaled_first (n : ℕ) : Tendsto
    (fun u : ℝ => (u:ℝ)^2 • iteratedDeriv n (first x u) 0) atTop
    (𝓝 (iteratedDeriv n (fun _ : ℝ => -Complex.I*x) 0)) := by
  have h := (((scaled (-x)).mul (scaled x)).mul ((small x).pow n)).const_mul
    (-Complex.I*x*(n.factorial:ℂ))
  have e : -Complex.I*x*(n.factorial:ℂ)*(1*1*0^n) =
      iteratedDeriv n (fun _ : ℝ => -Complex.I*x) 0 := by
    cases n <;> simp [iteratedDeriv_const]
  rw [e] at h
  apply h.congr'
  filter_upwards with u
  unfold first
  rw [iteratedDeriv_const_mul _ (contDiff_infty.mp (smooth hx u) n).contDiffAt,
    higher hx,← Complex.coe_smul,smul_eq_mul,Complex.ofReal_pow,pow_succ]
  ring

lemma phase_variation :
    Variation (fun u t => star (phase x (-u)) * phase x (t-u))
      (fun _ => 1) (fun t => (t:ℂ)*(-Complex.I*x)) := by
  have hf : Variation (first x) (fun _ => 0) (fun _ => -Complex.I*x) := by
    refine ⟨smooth_first hx,contDiff_const,contDiff_const,?_⟩
    intro n
    simpa using Expansion.pure (scaled_first hx n)
  have he := (Variation.fixed (show ContDiff ℝ ∞ (fun _ : ℝ => (1:ℂ)) from contDiff_const)).add
    ((Variation.fixed (show ContDiff ℝ ∞ (fun t : ℝ => (t:ℂ)) from
      Complex.ofRealCLM.contDiff)).product hf)
  exact he.congr (fun u t => (balance hx u t).symm) (fun _ => by simp) (fun _ => by simp)

end Pole

end Kpz.Yangian.BoundaryRow
