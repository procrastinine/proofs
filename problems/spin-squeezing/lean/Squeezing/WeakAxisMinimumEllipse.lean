module

public import Squeezing.WeakAxisMinimumReference

@[expose] public section

/-!
# Stability of all transverse noise measurements

Write the variance as the sum of its residual and regression parts.
Both amplitudes have small errors compared with the ideal standard
deviation of the chosen axis. Consequently every axis is controlled
at once, including directions very close to cancellation.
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


variable {N m : ℕ} {ρ : Op N} {D B D₀ B₀ u v ε x y w : ℝ}

def ellipse (D B u v : ℝ) := D*u^2+(B*u+v)^2

def distortion (ε : ℝ) := 2*ε*(2+ε)

theorem squared_error (he : 0 ≤ ε) (hw : 0 ≤ w)
    (hx : |x-y| ≤ ε*Real.sqrt w) (hy : y^2 ≤ w) :
    |x^2-y^2| ≤ ε*(2+ε)*w := by
  have ha : |y| ≤ Real.sqrt w := by
    rw [←Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hy
  have hb : |x+y| ≤ (2+ε)*Real.sqrt w := by
    have ht := abs_add_le (x-y) (2*y)
    rw [show x-y+2*y=x+y by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
    linear_combination hx + 2*ha + ht
  rw [sq_sub_sq,abs_mul]
  exact (mul_le_mul hb hx (abs_nonneg _) (by positivity)).trans_eq
    (by rw [mul_mul_mul_comm,←sq,Real.sq_sqrt hw,mul_comm (2+ε)])

theorem ellipse_error (he : 0 ≤ ε) (hd : 0 ≤ D) (hd' : 0 ≤ D₀)
    (hr : |Real.sqrt D-Real.sqrt D₀| ≤ ε*Real.sqrt D₀)
    (hm : |B-B₀| ≤ ε*Real.sqrt D₀) (u v : ℝ) :
    |ellipse D B u v - ellipse D₀ B₀ u v| ≤ distortion ε * ellipse D₀ B₀ u v := by
  have hw : 0 ≤ ellipse D₀ B₀ u v := by unfold ellipse; positivity
  have hu : (Real.sqrt D₀*u)^2 ≤ ellipse D₀ B₀ u v := by
    rw [mul_pow,Real.sq_sqrt hd',ellipse]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hk : (B₀*u+v)^2 ≤ ellipse D₀ B₀ u v :=
    le_add_of_nonneg_left (mul_nonneg hd' (sq_nonneg _))
  have h (x y : ℝ) (hxy : |x-y| ≤ ε*Real.sqrt D₀) :
      |x*u-y*u| ≤ ε*Real.sqrt (ellipse D₀ B₀ u v) := by
    have hz := Real.sqrt_le_sqrt hu
    rw [Real.sqrt_sq_eq_abs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at hz
    rw [←sub_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_right hxy (abs_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hz he)
  have h₁ := squared_error he hw (h _ _ hr) hu
  have h₂ := squared_error (x:=B*u+v) he hw (by rw [add_sub_add_right_eq_sub]; exact h _ _ hm) hk
  rw [mul_pow,mul_pow,Real.sq_sqrt hd,Real.sq_sqrt hd'] at h₁
  convert (abs_add_le _ _).trans (add_le_add h₁ h₂) using 1
  · unfold ellipse
    congr 1
    ring
  · unfold distortion
    ring

def noiseAxis (ρ : Op N) (u v : ℝ) := 4/(N:ℝ) * Mixed.noise ρ (transverse N u v)

theorem noiseAxis_eq (h : Centered ρ) (u v : ℝ) :
    noiseAxis ρ u v = ellipse (spinDet ρ) (cross ρ) u v := by
  rw [noiseAxis,Mixed.noise,transverse_mean,h.y,h.z,mul_zero,mul_zero,add_zero,
    zero_pow (by decide : 2 ≠ 0),sub_zero,transverse_normalized,
    secondZ_eq h.size h.axial,ellipse,spinDet]
  ring

def referenceCross (m : ℕ) (s : ℝ) := Mixed.shear m 1 (s/particles m)

def idealNoise (m : ℕ) (s u v : ℝ) :=
  ellipse (referenceDet m s) (referenceCross m s) u v

theorem idealNoise_eq (m : ℕ) (a τ u v : ℝ) :
    idealNoise m (a*τ/2) u v = noiseAxis (quench (ideal (m+2) a) τ) u v := by
  have hc := quench_centered (ideal_symmetric (m+2) a) (ideal_charge _ _) (ideal_reflection _ _) τ
  have hm := state_moments m (a*τ/2/particles m)
  rw [noiseAxis_eq hc,ideal_quench,spinDet,hm.2.1,hm.2.2.1]
  rfl


theorem noiseAxis_quench (G : Op N) (τ u v : ℝ) :
    noiseAxis (quench G τ) u v =
      4/(N:ℝ) * GuardHilbert.variance (transverse N u v)
        (Protection.schrodinger G τ (plusX N)) := by
  rw [noiseAxis,Mixed.noise,GraphCost.mean_eq,GraphCost.mean_eq]
  rfl

theorem reference_positive {s : ℝ} (hs : 0 ≤ s)
    (hh : 1+s/scale m ≤ 8*Real.sqrt (referenceDet m s)) : 0 < referenceDet m s := by
  have hn := scale_positive m
  have hu : 0 < 1+s/scale m := by positivity
  exact Real.sqrt_pos.mp (pos_of_mul_pos_right (hu.trans_le hh) (by norm_num))

theorem Readout.ellipse {σ : Op (m+2)} {s e : ℝ} (h : Readout σ s e)
    (hs : 0 ≤ s) (he : 0 ≤ e) (hh : 1+s/scale m ≤ 8*Real.sqrt (referenceDet m s))
    (u v : ℝ) :
    |noiseAxis σ u v - idealNoise m s u v| ≤ distortion (16*e)*idealNoise m s u v := by
  have ht : tolerance m s e ≤ 16*e*Real.sqrt (referenceDet m s) := by
    rw [tolerance]
    linear_combination 2*e*hh
  rw [noiseAxis_eq h.compare.centered]
  apply ellipse_error (by positivity) h.compare.centered.det_nonnegative
    (reference_positive hs hh).le _ (h.compare.shear.trans ht)
  have hd := h.compare.residual
  rw [add_zero] at hd
  exact hd.trans ht

namespace Protocol
variable (p : Protocol n H a δ)
include p

theorem ellipse :
    ∀ᶠ k in atTop, ∀ τ, 0 ≤ τ → a k*τ/2 ≤ horizon (n k) → ∀ u v,
      |noiseAxis (quench (H k) τ) u v - idealNoise (n k) (a k*τ/2) u v| ≤
        distortion (16*δ k)*idealNoise (n k) (a k*τ/2) u v := by
  filter_upwards [p.readout,p.coupling,p.nn,p.size.eventually reference_floor]
    with k hr ha he hf τ ht hh u v
  have hs : 0 ≤ a k*τ/2 := by positivity
  exact (hr τ ht).ellipse hs he (hf _ ⟨hs,hh⟩) u v

theorem uniform_ellipse {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ τ, 0 ≤ τ → a k*τ/2 ≤ horizon (n k) → ∀ u v,
      |noiseAxis (quench (H k) τ) u v - noiseAxis (quench (ideal (n k+2) (a k)) τ) u v| ≤
        ε*noiseAxis (quench (ideal (n k+2) (a k)) τ) u v := by
  have ht : Tendsto (fun k => distortion (16*δ k)) atTop (𝓝 0) := by
    simpa only [distortion,mul_zero,zero_mul] using
      ((p.error.const_mul 16).const_mul 2).mul ((p.error.const_mul 16).const_add 2)
  filter_upwards [p.ellipse,ht.eventually_le_const hε,p.coupling,p.size.eventually reference_floor]
    with k he hm ha hf τ hτ hh u v
  rw [←idealNoise_eq]
  apply (he τ hτ hh u v).trans
  have hs : 0 ≤ a k*τ/2 := by positivity
  have := reference_positive hs (hf _ ⟨hs,hh⟩)
  exact mul_le_mul_of_nonneg_right hm (by unfold idealNoise Minimum.ellipse; positivity)

end Protocol

end Minimum
end Squeezing.WeakAxis
