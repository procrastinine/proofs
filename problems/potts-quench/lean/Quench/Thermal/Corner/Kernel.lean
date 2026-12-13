module

public import Quench.Thermal.Crossing.Box
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# A regularized power integral at a corner of the spacelike region
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Thermal.Corner

open Complex Metric MeasureTheory
open scoped Real
open Potts.HarmonicBox

variable {δ ε s p u R c y : ℝ} {z : ℂ} {K : ℂ → ℂ} {H : ℝ → ℝ}

/-- The growth hypothesis is needed in the open upper half-plane only.
The lower edge is controlled by the sign of the real part. -/
structure Data (K : ℂ → ℂ) (H : ℝ → ℝ) : Prop where
  hol : ∀ z : ℂ, 0 < z.im ∨ (z.im = 0 ∧ 0 < z.re ∧ z.re ≤ 1) → DifferentiableAt ℂ K z
  bottom : ∀ x : ℝ, 0 < x → x ≤ 1 → (K x).re ≤ 0
  upper : ∀ z : ℂ, 0 < z.im → ‖K z‖ ≤ H z.im
  decreasing : ∀ x y : ℝ, 0 < x → x ≤ y → H y ≤ H x

def Bound (H : ℝ → ℝ) (u : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 < y → y ≤ 1 → H y * y^u ≤ C

/-- The factor vanishing at the left endpoint on the real axis lets
the vertical line approach the corner at fixed ε. -/
def kernel (δ ε s p : ℝ) (z : ℂ) :=
  (z-δ)^4 * z^((s-5:ℝ):ℂ) * (z+ε)^((p-s:ℝ):ℂ)

def test (K : ℂ → ℂ) (δ ε s p : ℝ) (z : ℂ) := kernel δ ε s p z * K z

def edge (K : ℂ → ℂ) (δ ε s p : ℝ) (y : ℝ) :=
  I * test K δ ε s p ((δ:ℂ)+y*I)

theorem kernel_diff (s p : ℝ) (δ : ℝ) (he : 0 < ε) (hz : 0 < z.re ∨ z.im ≠ 0) :
    DifferentiableAt ℂ (kernel δ ε s p) z := by
  have h₁ : z ∈ slitPlane := mem_slitPlane_iff.mpr hz
  have h₂ : z+(ε:ℂ) ∈ slitPlane := by
    rw [mem_slitPlane_iff,add_re,add_im,ofReal_re,ofReal_im,add_zero]
    exact hz.imp_left fun h => add_pos h he
  exact ((differentiableAt_id.sub_const _ |>.pow 4).mul
    (differentiableAt_id.cpow_const h₁)).mul
    ((differentiableAt_id.add_const _).cpow_const h₂)

theorem Data.test_diff (h : Data K H) (s p : ℝ) (he : 0 < ε) (hd : 0 < δ)
    (hz : z ∈ box δ 1 0 1) : DifferentiableAt ℂ (test K δ ε s p) z := by
  have h₁ := hd.trans_le hz.1
  exact (kernel_diff s p δ he (.inl h₁)).mul (h.hol z
    ((lt_or_eq_of_le hz.2.2.1).imp_right fun ht => ⟨ht.symm,h₁,hz.2.1⟩))

theorem Data.test_bottom (h : Data K H) (δ s p : ℝ) (he : 0 < ε)
    {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    (test K δ ε s p x).re ≤ 0 := by
  have hk : kernel δ ε s p x = (((x-δ)^4 * x^(s-5) * (x+ε)^(p-s) : ℝ):ℂ) := by
    rw [kernel,ofReal_mul,ofReal_mul,ofReal_pow,ofReal_sub x δ,ofReal_cpow hx.le,
      ofReal_cpow (add_nonneg hx.le he.le),ofReal_add]
  rw [test,hk,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (h.bottom x hx hx')

theorem edge_limit (h : Data K H) (s p : ℝ) (_he : 0 < ε) (hy : 0 < y) :
    Tendsto (fun δ : ℝ => edge K δ ε s p y) (𝓝 0) (𝓝 (edge K 0 ε s p y)) := by
  have hi : 0 < (((0:ℝ):ℂ)+y*I).im := by simpa using hy
  have hh := (h.hol _ (.inl hi)).continuousAt.comp (f := fun δ : ℝ => (δ:ℂ)+y*I)
    (show ContinuousAt (fun δ : ℝ => (δ:ℂ)+y*I) 0 by fun_prop)
  have hs : (((0:ℝ):ℂ)+y*I) ∈ slitPlane := mem_slitPlane_iff.mpr (.inr hi.ne')
  have hs' : (((0:ℝ):ℂ)+y*I)+ε ∈ slitPlane :=
    mem_slitPlane_iff.mpr (.inr (by simpa using hy.ne'))
  apply ContinuousAt.tendsto
  unfold edge test kernel
  exact continuousAt_const.mul (((((by fun_prop : ContinuousAt
    (fun δ : ℝ => (δ:ℂ)+y*I-δ) 0).pow 4).mul
      (ContinuousAt.cpow (by fun_prop) continuousAt_const hs)).mul
        (ContinuousAt.cpow (by fun_prop) continuousAt_const hs')).mul hh)

end Quench.Thermal.Corner
end
