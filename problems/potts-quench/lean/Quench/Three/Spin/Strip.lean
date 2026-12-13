module

public import Quench.Three.Spin.Complex

/-!
# The holomorphic strip of a transverse spin insertion
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Modular
open scoped Real

variable {w : ℕ → Weights} {u C a r θ t : ℝ} {j : ℕ} {z : ℂ}

open Complex

/-- The short and long circumferences are 2π and 2π(j+1). -/
def period (j : ℕ) : ℝ := j+1

theorem period_one (j : ℕ) : 1 ≤ period j := by simp [period]

theorem period_pos (j : ℕ) : 0 < period j := zero_lt_one.trans_le (period_one j)

def factor (j : ℕ) := Real.exp ((2*π/15)*(1/period j - period j))

def across (w : ℕ → Weights) (j : ℕ) (θ : ℝ) (z : ℂ) :=
  (factor j:ℂ)*series (w j) (↑((2*π-θ)/period j)) (↑(θ/period j)) (z/↑(period j))

def along (v : Weights) (j : ℕ) (θ : ℝ) (z : ℂ) :=
  series v (↑(2*π*period j)-z) z θ

theorem factor_pos (j : ℕ) : 0 < factor j := Real.exp_pos _

theorem factor_le (j : ℕ) : factor j ≤ 1 := by
  have hs : 1/period j ≤ 1 := (div_le_one (period_pos _)).mpr (period_one _)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr (hs.trans (period_one j))))

theorem strip (j : ℕ) (hz : |z.im| + |π-θ| < π) :
    |(z/↑(period j)).im| < (↑((2*π-θ)/period j):ℂ).re ∧
    |(z/↑(period j)).im| < (↑(θ/period j):ℂ).re := by
  simp only [div_ofReal_im,ofReal_re,abs_div,abs_of_pos (period_pos j),
    div_lt_div_iff_of_pos_right (period_pos j)]
  constructor <;> linarith [le_abs_self (π-θ),neg_le_abs (π-θ)]

theorem signed_axis (v : Weights) (hv : ∀ p, 0 ≤ v p) (s t y : ℝ) :
    (series v s t (y*I)).im = 0 ∧ 0 ≤ (series v s t (y*I)).re := by
  let b (p : Label × Label) := v p * Real.exp
    (-s*energy p.1-t*energy p.2-y*((p.1.spin:ℝ)-p.2.spin))
  have h : series v s t (y*I) = ↑(∑' p, b p) := by
    rw [series,ofReal_tsum]
    refine tsum_congr fun p => ?_
    rw [kernel,show (y:ℂ)*I*I = -(y:ℂ) by rw [mul_assoc,I_mul_I,mul_neg_one]]
    unfold b
    push_cast
    ring_nf
  rw [h,ofReal_im,ofReal_re]
  exact ⟨rfl,tsum_nonneg fun _ => mul_nonneg (hv _) (Real.exp_pos _).le⟩

namespace Rotatable

variable {v : Weights} (h : Rotatable v w u)
include h

theorem across_analytic (j : ℕ) (hz : |z.im| + |π-θ| < π) : AnalyticAt ℂ (across w j θ) z := by
  have hl := strip j hz
  exact analyticAt_const.mul
    ((h.rotated j).analytic (s := fun _ => (↑((2*π-θ)/period j):ℂ)) (t := fun _ => (↑(θ/period j):ℂ))
      (θ := fun y => y/↑(period j)) (by fun_prop) (by fun_prop) (by fun_prop) hl.1 hl.2)

theorem across_positive (j : ℕ) (θ t : ℝ) :
    (across w j θ (t*I)).im = 0 ∧ 0 ≤ (across w j θ (t*I)).re := by
  have he : (t:ℂ)*I / ↑(period j) = ↑(t/period j)*I := by rw [ofReal_div,div_mul_eq_mul_div]
  obtain ⟨hi,hr⟩ := signed_axis (w j) (h.nonneg_rot j) ((2*π-θ)/period j) (θ/period j) (t/period j)
  rw [across,he,mul_im,mul_re,hi,ofReal_re,ofReal_im,mul_zero,zero_mul,zero_mul,sub_zero,add_zero]
  exact ⟨rfl,mul_nonneg (factor_pos _).le hr⟩

theorem across_bound (ha : a ∈ Set.Ioo 0 π) :
    ∃ B : ℝ, 0 < B ∧ ∀ j θ z, |z.im| + |π-θ| ≤ a →
      ‖across w j θ z‖ ≤ B * Real.exp (B*j) := by
  obtain ⟨B,hB,hb⟩ := h.damped_rot (π-a) (sub_pos.mpr ha.2)
  refine ⟨B,hB,?_⟩
  intro j θ z hz
  have h₁ : (π-a)/period j + |(z/↑(period j)).im| ≤ (↑((2*π-θ)/period j):ℂ).re ∧
      (π-a)/period j + |(z/↑(period j)).im| ≤ (↑(θ/period j):ℂ).re := by
    simp only [div_ofReal_im,ofReal_re,abs_div,abs_of_pos (period_pos j),← add_div,
      div_le_div_iff_of_pos_right (period_pos j)]
    constructor <;> linarith [le_abs_self (π-θ),neg_le_abs (π-θ)]
  have hn := norm_term_bound (h.nonneg_rot j) h₁.1 h₁.2
  have hs := (hb j).1.of_norm_bounded hn
  rw [across,norm_mul,norm_real,Real.norm_of_nonneg (factor_pos _).le,series]
  exact (mul_le_of_le_one_left (norm_nonneg _) (factor_le _)).trans
    ((norm_tsum_le_tsum_norm hs.norm).trans
      ((hs.norm.tsum_le_tsum hn (hb j).1).trans (hb j).2))

end Rotatable

namespace Control

variable (h : Control w u)
include h

theorem across_analytic (j : ℕ) (hz : |z.im| + |π-θ| < π) : AnalyticAt ℂ (across w j θ) z :=
  h.rotatable.across_analytic j hz

theorem across_positive (j : ℕ) (θ t : ℝ) :
    (across w j θ (t*I)).im = 0 ∧ 0 ≤ (across w j θ (t*I)).re :=
  h.rotatable.across_positive j θ t

theorem across_bound (ha : a ∈ Set.Ioo 0 π) :
    ∃ B : ℝ, 0 < B ∧ ∀ j θ z, |z.im| + |π-θ| ≤ a →
      ‖across w j θ z‖ ≤ B * Real.exp (B*j) :=
  h.rotatable.across_bound ha

end Control

end Quench.Potts.Three.Magnetic
end
