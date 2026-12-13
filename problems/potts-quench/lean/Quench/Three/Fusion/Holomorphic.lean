module

public import Quench.Three.Fusion.Coordinates

/-!
# Zero-free scalar denominators

On its central strip each auxiliary eigenvalue is holomorphic, including
the real segment. The full nonreal domain is allowed as well. The three
strips have different widths because the rows are staggered.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

variable {n : ℕ} {t : ℂ}

theorem d_nonzero (hp : 0 < t.re) (hm : t.re < 6) : d t ≠ 0 := by
  have h : (θ t).re = ell * t.re := by simp [θ]
  refine mul_ne_zero two_ne_zero (Inversion.sin_nonzero ?_ ?_)
  · rw [h]
    exact mul_pos ell_pos hp
  · rw [h]
    have he : Real.pi = ell * 6 := by unfold ell; ring
    rw [he]
    exact mul_lt_mul_of_pos_left hm ell_pos

theorem d_nonzero_abs (h₁ : t.re ≠ 0) (h₂ : |t.re| < 6) : d t ≠ 0 := by
  rcases h₁.lt_or_gt with h | h
  · have he := d_nonzero (t := -t) (by simpa using h)
      (by rw [Complex.neg_re]; exact (neg_le_abs _).trans_lt h₂)
    rwa [d_neg, neg_ne_zero] at he
  exact d_nonzero h ((le_abs_self _).trans_lt h₂)

theorem f_diff (n : ℕ) : Differentiable ℂ (f n) := d_diff.pow _

theorem d_central {a : ℝ} (_ha : 0 < a) (hb : a ≤ 3) (h : |t.re| < a) :
    d (t-a) ≠ 0 ∧ d (t+a) ≠ 0 := by
  have h' := abs_lt.mp h
  constructor
  · apply d_nonzero_abs
    · rw [Complex.sub_re, Complex.ofReal_re]
      linarith
    · rw [Complex.sub_re, Complex.ofReal_re, abs_lt]
      constructor <;> linarith
  · apply d_nonzero
    · rw [Complex.add_re, Complex.ofReal_re]
      linarith
    · rw [Complex.add_re, Complex.ofReal_re]
      linarith

theorem d_shifted (h : |t.re| < 2) :
    d (t+3-1) ≠ 0 ∧ d (t+3+1) ≠ 0 := by
  have h' := abs_lt.mp h
  constructor <;> apply d_nonzero <;> simp <;> linarith

theorem d_imaginary {s : ℝ} (h : t.im ≠ 0) :
    d (t-s) ≠ 0 ∧ d (t+s) ≠ 0 :=
  ⟨d_ne (by simpa using h), d_ne (by simpa using h)⟩

namespace Level

variable (L : Level n)

theorem y_diff_at (hm : d (t-1) ≠ 0) (hp : d (t+1) ≠ 0) : DifferentiableAt ℂ L.y t := by
  let k := fun z => L.V z * L.V (z+1) / (f n (z-1) * f n (z+1)) - 1
  have eq : L.y =ᶠ[𝓝 t] k := by
    have hm' : ContinuousAt (fun z => d (z-1)) t := by unfold d θ; fun_prop
    have hp' : ContinuousAt (fun z => d (z+1)) t := by unfold d θ; fun_prop
    filter_upwards [hm'.eventually_ne hm, hp'.eventually_ne hp] with z h₁ h₂
    exact L.y_regular h₁ h₂
  refine DifferentiableAt.congr_of_eventuallyEq (f := k) ?_ eq
  have hV := L.V_diff
  have hf := f_diff n
  have hn : f n (t-1) * f n (t+1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hp)
  unfold k
  fun_prop (disch := assumption)

theorem y_diff (h : |t.re| < 1 ∨ t.im ≠ 0) : DifferentiableAt ℂ L.y t := by
  have he : d (t-1) ≠ 0 ∧ d (t+1) ≠ 0 := by
    rcases h with h | h
    · simpa using d_central (show (0:ℝ) < 1 by norm_num) (by norm_num) h
    simpa using d_imaginary (s := 1) h
  exact L.y_diff_at he.1 he.2

theorem z_diff (h : |t.re| < 2 ∨ t.im ≠ 0) : DifferentiableAt ℂ L.z t := by
  have he : d (t+3-1) ≠ 0 ∧ d (t+3+1) ≠ 0 := by
    rcases h with h | h
    · exact d_shifted h
    simpa using d_imaginary (s := 1) (t := t+3) (by simpa using h)
  change DifferentiableAt ℂ (L.y ∘ fun z => z+3) t
  exact (L.y_diff_at he.1 he.2).comp t
    (show DifferentiableAt ℂ (fun z => z+3) t by fun_prop)

theorem w_diff (h : |t.re| < 3/2 ∨ t.im ≠ 0) : DifferentiableAt ℂ L.w t := by
  have he : d (t-3/2) ≠ 0 ∧ d (t+3/2) ≠ 0 := by
    rcases h with h | h
    · simpa using d_central (show (0:ℝ) < 3/2 by norm_num) (by norm_num) h
    simpa using d_imaginary (s := 3/2) h
  have hz : f n (t-3/2) * f n (t+3/2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ he.1) (pow_ne_zero _ he.2)
  have hV := L.V_diff
  have hf := f_diff n
  rw [funext L.w_formula]
  fun_prop (disch := assumption)

end Level

end Quench.Potts.Three.Spectral
end
