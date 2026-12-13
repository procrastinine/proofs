import Kpz.Profile.WaveExchangeFamilies
import Kpz.Profile.ScatterMarkov

/-!
# Polynomial approximation for logarithms of the exchange eigenvalues
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Filter Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator Topology Kronecker ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d a s t : ℕ}


open Real
namespace Chain

variable {L : List ℝ} {x z : ℝ}

lemma value_pos (hg : ∀ z ∈ L, 1 ≤ |z|) (hx : |x| < 1) : 0 < value L x := by
  induction L with
  | nil => simp [value]
  | cons z L ih =>
    rw [value_cons]
    exact mul_pos (relative_ratio hx (hg z (by simp))).2 (ih fun t ht => hg t (by simp [ht]))

lemma value_neg (L : List ℝ) (x : ℝ) : value L (-x) = (value L x)⁻¹ := by
  induction L with
  | nil => simp [value]
  | cons z L ih => rw [value_cons,value_cons,ih,sub_neg_eq_add,← sub_eq_add_neg,mul_inv,inv_div]

def partialLog (n : ℕ) (z x : ℝ) := ∑ j ∈ range n, (x/z)^(j+1)/((j:ℝ)+1)

lemma partial_poly (n : ℕ) (z : ℝ) : PolyBound n (fun t : ℝ => (partialLog n z t:ℂ)) := by
  induction n with
  | zero => simp only [partialLog,range_zero,sum_empty]; exact PolyBound.const _
  | succ n ih =>
    have hh := (PolyBound.parameter.mul_const ((z:ℂ)⁻¹)).pow (n+1)
    rw [mul_one] at hh
    simp only [partialLog,sum_range_succ,Complex.ofReal_add,Complex.ofReal_div,
      Complex.ofReal_pow]
    simp only [div_eq_mul_inv]
    exact (ih.mono (Nat.le_succ _)).add (hh.mul_const _)

lemma partial_error (n : ℕ) (hz : 1 ≤ |z|) (hx : |x| ≤ 1/2) :
    |partialLog n z x + log (1-x/z)| ≤ (1:ℝ)/2^n := by
  have hw : |x/z| ≤ 1/2 := by rw [abs_div]; exact (div_le_self (abs_nonneg x) hz).trans hx
  refine (Real.abs_log_sub_add_sum_range_le (by linarith : |x/z| < 1) n).trans ?_
  calc
    _ ≤ (1/2:ℝ)^(n+1) / (1/2) := by
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hw _)
        (by norm_num) (by linarith)
    _ = _ := by rw [pow_succ,one_div,inv_pow]; ring

def approxLog (n : ℕ) (L : List ℝ) (x : ℝ) :=
  (L.map (fun z => partialLog n z x - partialLog n z (-x))).sum

lemma approx_poly (n : ℕ) (L : List ℝ) :
    PolyBound n (fun t : ℝ => (approxLog n L t:ℂ)) := by
  induction L with
  | nil => simp only [approxLog,List.map_nil,List.sum_nil]; exact PolyBound.const _
  | cons z L ih =>
    have he : PolyBound n (fun t : ℝ => (partialLog n z (-t):ℂ)) := by
      simpa only [neg_one_mul,zero_add] using (partial_poly n z).affine 0 (-1)
    simp only [approxLog,List.map_cons,List.sum_cons,Complex.ofReal_add,Complex.ofReal_sub]
    exact ((partial_poly n z).sub he).add ih

lemma approx_error (n : ℕ) (hg : ∀ z ∈ L, 1 ≤ |z|) (hx : |x| ≤ 1/2) :
    |approxLog n L x - log (value L x)| ≤ 2*(L.length:ℝ)/2^n := by
  induction L with
  | nil => simp [approxLog,value]
  | cons z L ih =>
    have hz := hg z (by simp)
    have hg' : ∀ u ∈ L, 1 ≤ |u| := fun u hu => hg u (by simp [hu])
    have hx' : |x| < 1 := by linarith
    have hz' : z ≠ 0 := by intro h; norm_num [h] at hz
    have hu := relative_ratio hx' hz
    have hv : z+x ≠ 0 := by
      have := (relative_ratio (by rwa [abs_neg] : |-x| < 1) hz).1
      rwa [sub_neg_eq_add] at this
    have hl : log ((z+x)/(z-x)) = log (1-(-x)/z) - log (1-x/z) := by
      rw [show 1-(-x)/z=(z+x)/z by field_simp; ring,show 1-x/z=(z-x)/z by field_simp,
        log_div hv hu.1,log_div hv hz',log_div hu.1 hz']
      ring
    rw [value_cons,log_mul hu.2.ne' (value_pos hg' hx').ne',hl,List.length_cons,Nat.cast_succ]
    change |partialLog n z x - partialLog n z (-x) + approxLog n L x - _| ≤ _
    rw [show (2:ℝ)*(L.length+1)/2^n=2*L.length/2^n+2*(1/2^n) by ring]
    exact abs_le.mpr (by
      have h₁ := abs_le.mp (partial_error n hz hx)
      have h₂ := abs_le.mp (partial_error (x := -x) n hz (by rwa [abs_neg]))
      have h₃ := abs_le.mp (ih hg')
      constructor <;> linarith)

end Chain


end Kpz.Profile.Scatter
