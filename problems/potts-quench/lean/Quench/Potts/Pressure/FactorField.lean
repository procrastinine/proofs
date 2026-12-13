module

public import Quench.Potts.Pressure.FactorBoundary
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Adding logarithmic boundary data without a loss in the strip growth bound
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Factor

open Real

def point (y : ℝ) := (y:ℂ) * Complex.I

@[simp] theorem point_re (y : ℝ) : (point y).re = 0 := by simp [point]
@[simp] theorem point_im (y : ℝ) : (point y).im = y := by simp [point]

/-- The last inequality controls growth by the values on the boundary. -/
structure Field where
  f : ℂ → ℂ
  analytic : ∀ w ∈ region, AnalyticAt ℂ f w
  star_eq : ∀ w ∈ region, f (star w) = star (f w)
  zero : f 0 = 0
  nonneg : ∀ w : ℂ, 0 ≤ w.re → 0 ≤ (f w).re
  upper : ∀ (w : ℂ) (y : ℝ), 0 ≤ w.re → ‖w‖ ≤ y^2 →
    (f w).re ≤ 2 * (f (curve (point y))).re

namespace Field

def add (F G : Field) : Field where
  f w := F.f w + G.f w
  analytic w hw := (F.analytic w hw).add (G.analytic w hw)
  star_eq w hw := by rw [F.star_eq w hw, G.star_eq w hw,star_add]
  zero := by rw [F.zero,G.zero,zero_add]
  nonneg w hw := by rw [Complex.add_re]; exact add_nonneg (F.nonneg _ hw) (G.nonneg _ hw)
  upper w y hw hy := by
    simp only [Complex.add_re]
    linarith [F.upper w y hw hy,G.upper w y hw hy]

variable {a : ℝ} {w : ℂ}

def single (ha : 1 ≤ a) : Field where
  f := potential a
  analytic _ hw := potential_analytic ha hw
  star_eq _ hw := potential_star ha hw
  zero := potential_zero _
  nonneg _ hw := potential_nonneg ha hw
  upper w y hw hy := by
    rw [potential_edge ha (point_re _),point_im]
    exact (potential_re_le ha hw).trans
      (mul_le_mul_of_nonneg_left (term_re_le ha hw hy) (by norm_num))

variable {ι : Type*} {d : ι → ℝ} (hd : ∀ i, 1 ≤ d i) (hs : Summable (fun i => coeff (d i)))

include hd hs in
theorem summable (hw : w ∈ region) : Summable (fun i => potential (d i) w) :=
  Summable.of_norm_bounded ((hs.mul_left 4).mul_right ‖w‖) (fun i => potential_le (hd i) hw)

def family : Field where
  f w := ∑' i, potential (d i) w
  analytic _ hw := analytic_sum (F := fun i => potential (d i)) (hs.mul_left 4)
    (fun i _ h => (potential_analytic (hd i) h).differentiableAt)
    (fun i _ h => potential_le (hd i) h) hw
  star_eq w hw := by
    rw [tsum_star]
    exact tsum_congr fun i => potential_star (hd i) hw
  zero := by simp
  nonneg w hw := by
    rw [Complex.re_tsum (summable hd hs (mem_region hw))]
    exact tsum_nonneg fun i => potential_nonneg (hd i) hw
  upper w y hw hy := by
    have h₁ := Complex.hasSum_re (summable hd hs (mem_region hw)).hasSum
    have h₂ := Complex.hasSum_re (summable hd hs
      (curve_mem (band_of_left (point_re y)))).hasSum
    exact hasSum_le (fun i => (single (hd i)).upper w y hw hy) h₁ (h₂.mul_left 2)

theorem family_edge {z : ℂ} (hz : z.re = 0) :
    HasSum (fun i => data (d i) z.im) ((family hd hs).f (curve z)).re := by
  have h := Complex.hasSum_re (summable hd hs (curve_mem (band_of_left hz))).hasSum
  exact h.congr_fun (fun i => (potential_edge (hd i) hz).symm)

variable (F : Field)

def φ (z : ℂ) := F.f (curve z)

theorem analytic_curve {z : ℂ} (hz : z ∈ band) : AnalyticAt ℂ F.φ z :=
  (F.analytic _ (curve_mem hz)).comp
    (show AnalyticAt ℂ curve z by unfold curve; fun_prop)

@[simp] theorem φ_zero : F.φ 0 = 0 := by simp [φ,curve,F.zero]

theorem φ_reflect {z : ℂ} (hz : z ∈ band) : F.φ (reflect z) = star (F.φ z) := by
  have h : curve (reflect z) = star (curve z) := by simp [curve,reflect,mul_comm]
  rw [φ,φ,h,F.star_eq _ (curve_mem hz)]

theorem φ_deriv : HasDerivAt F.φ ((deriv F.φ 0).re:ℂ) 0 := by
  have h := (F.analytic_curve (band_of_left (z := 0) rfl)).differentiableAt.hasDerivAt
  have h' := h.conj_conj
  rw [map_zero] at h'
  have he : star (deriv F.φ 0) = deriv F.φ 0 := by
    refine (h'.congr_of_eventuallyEq (f₁ := F.φ) ?_).unique h
    have hm : ∀ᶠ z in 𝓝 (0:ℂ), curve z ∈ region :=
      (show Continuous curve by unfold curve;fun_prop).continuousAt
        (region_open.mem_nhds (by simp [curve,region]))
    filter_upwards [hm] with z hz
    change F.f (curve z) = star (F.f (curve (star z)))
    rw [show curve (star z) = star (curve z) by simp [curve],F.star_eq _ hz,star_star]
  rwa [Complex.conj_eq_iff_re.mp he]

end Field

end Quench.Potts.Factor
end
