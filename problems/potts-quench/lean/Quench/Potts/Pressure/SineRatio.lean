module

public import Quench.Potts.Analytic.StripSine
public import Quench.Potts.EntireRow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Mathlib.Analysis.PSeries

/-!
# The sine product with the bulk row normalization divided out
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Factor

open Real

def spacing (l : ℝ) (j : ℕ) : ℝ := (π/l) * ((j:ℝ)+1)

def minus (l : ℝ) (j : ℕ) := spacing l j - 1

def plus (l : ℝ) (j : ℕ) := spacing l j + 1

def productTerm (l : ℝ) (x : ℂ) (j : ℕ) : ℂ := 1 - (x/spacing l j)^2

def ratio (l : ℝ) (z : ℂ) (j : ℕ) :=
  (1 + z/minus l j) * (1 - z/plus l j)

def rowProduct (l : ℝ) (z : ℂ) (n : ℕ) :=
  (1-z) * ∏ j ∈ range n, ratio l z j

variable {l : ℝ} {z : ℂ}

theorem spacing_le (hl : 0 < l) (hl' : l < π/2) (j : ℕ) : (j:ℝ)+1 ≤ minus l j := by
  have hp : 2 < π/l := (lt_div_iff₀ hl).mpr (by linarith)
  unfold minus spacing
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

theorem minus_one (hl : 0 < l) (hl' : l < π/2) (j : ℕ) : 1 ≤ minus l j :=
  le_trans (by simp) (spacing_le hl hl' j)

theorem plus_le (hl : 0 < l) (hl' : l < π/2) (j : ℕ) : (j:ℝ)+1 ≤ plus l j := by
  have h := spacing_le hl hl' j
  unfold plus
  unfold minus at h
  linarith

theorem plus_one (hl : 0 < l) (hl' : l < π/2) (j : ℕ) : 1 ≤ plus l j :=
  le_trans (by simp) (plus_le hl hl' j)

theorem product_ratio (hl : 0 < l) (hl' : l < π/2) (z : ℂ) (j : ℕ) :
    ratio l z j = productTerm l (1-z) j / productTerm l 1 j := by
  have h : 1 ≤ minus l j := minus_one hl hl' j
  unfold minus at h
  have ha : (spacing l j:ℂ) - 1 ≠ 0 := sub_ne_zero.mpr
    (Complex.ofReal_ne_one.mpr (by linarith))
  have hb : (spacing l j:ℂ) + 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hc : (spacing l j:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have he : productTerm l 1 j ≠ 0 := by
    have hg : productTerm l 1 j =
        ((spacing l j:ℂ) - 1) * ((spacing l j:ℂ) + 1) / (spacing l j:ℂ)^2 := by
      unfold productTerm
      field_simp
      ring
    rw [hg]
    exact div_ne_zero (mul_ne_zero ha hb) (pow_ne_zero _ hc)
  rw [eq_div_iff he]
  unfold ratio minus plus productTerm
  push_cast
  field_simp
  ring

theorem raw_sine_product (hl : 0 < l) (x : ℂ) :
    Tendsto (fun n : ℕ => (l:ℂ) * x * ∏ j ∈ range n, productTerm l x j)
      atTop (𝓝 (Complex.sin ((l:ℂ)*x))) := by
  have h := Complex.tendsto_euler_sin_prod ((l:ℂ)*x/π)
  have hp := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hq := Complex.ofReal_ne_zero.mpr hl.ne'
  rw [mul_div_cancel₀ _ hp] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  refine congrArg ((l:ℂ) * x * ·) (prod_congr rfl fun j _ => ?_)
  have hj : (j:ℂ)+1 ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero j)
  unfold productTerm spacing
  push_cast
  field_simp

theorem rowProduct_limit (hl : 0 < l) (hl' : l < π/2) (z : ℂ) :
    Tendsto (rowProduct l z) atTop (𝓝 (amplitude l (1-z))) := by
  have hp := Complex.ofReal_ne_zero.mpr hl.ne'
  have hs : Complex.sin ((l:ℂ)*1) ≠ 0 := by
    simpa [Inversion.wave,hl.ne'] using wave_one_ne hl.le hl'
  unfold amplitude Inversion.wave
  simp only [ite_eq_right hl.ne']
  refine ((raw_sine_product hl (1-z)).div (raw_sine_product hl 1) hs).congr'
    (Eventually.of_forall fun n => ?_)
  rw [rowProduct]
  simp_rw [product_ratio hl hl']
  rw [prod_div_distrib,Pi.div_apply,mul_one, mul_assoc, mul_div_mul_left _ _ hp, mul_div_assoc]

end Quench.Potts.Factor
end
