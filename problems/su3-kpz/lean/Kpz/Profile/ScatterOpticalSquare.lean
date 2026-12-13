import Kpz.Profile.ScatterOpticalDual

/-!
# A real inequality with no singular momentum denominator

After multiplying by the row denominator, the complex numerator is
a real multiple of the momentum phase plus a real multiple of one
minus that phase. Its squared norm is a polynomial in the lattice
dispersion squared.
-/

noncomputable section
open Matrix Real MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate BoundedContinuousFunction ENNReal

namespace Kpz.Profile.Optical

open Kpz.Inputs Kpz.Fibre Kpz.Rows Kpz.Setting Kpz.Transport Kpz.ZeroMomentum

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

private lemma phase_norm (A B k : ℝ) :
    let z := Complex.exp (-(k:ℂ)*Complex.I)
    ‖(A:ℂ)*z + (B:ℂ)*(1-z)‖^2 = A^2 + B*(B-A)*Dk k^2 := by
  intro z
  unfold z
  rw [Complex.sq_norm,z_eq,Complex.normSq_apply,Dk_sq]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im]
  linear_combination (A-B)^2 * Real.sin_sq_add_cos_sq k

private lemma clear_phase (z : ℂ) (W γ u b x : ℝ) (hw : 0 < W)
    (hz : 1-((1-1/W:ℝ):ℂ)*z ≠ 0) :
    (z+(W:ℂ)*(1-z)) *
      (1+((γ/W:ℝ):ℂ)*((z-1)/(1-((1-1/W:ℝ):ℂ)*z))+
        (b:ℂ)*((((2*u*γ/W^2)*x:ℝ):ℂ)*z/(1-((1-1/W:ℝ):ℂ)*z))) =
      ((1+2*b*u*γ/W*x:ℝ):ℂ)*z + ((W-γ:ℝ):ℂ)*(1-z) := by
  have hh : (W:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have he : z+(W:ℂ)*(1-z) = (W:ℂ)*(1-((1-1/W:ℝ):ℂ)*z) := by
    push_cast
    field_simp
    ring
  have hmul (D A B c Y : ℂ) (hD : D ≠ 0) :
      D*(1+A*(B/D)+c*(Y/D)) = D+A*B+c*Y := by field_simp
  rw [he,mul_assoc,hmul _ _ _ _ _ hz]
  push_cast
  field_simp
  ring

/-- The exact squared two-parameter inequality, including zero
momentum, with the current and charge terms in a common phase. -/
theorem square_rectangular_overlaps (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {a s : ℕ} (ha₁ : 1 ≤ a) (ha : a ≤ d) (hs : 1 ≤ s) (u b k : ℝ) :
    let W := rowDenom a s u
    let A := 1+2*b*u*rowVariance d a s/W*Dk k^2
    let B := W-rowVariance d a s
    A^2+B*(B-A)*Dk k^2 ≤
      (1+W*(W-1)*Dk k^2)*(∫ ω, Real.sqrt (1+b^2*ω^2) ∂Sk q k)^2 := by
  intro W A B
  let z := Complex.exp (-(k:ℂ)*Complex.I)
  have hw : 1 ≤ W := rowDenom_ge ha₁ hs u
  have hw' : 0 < W := by linarith
  have hz : 1-((1-1/W:ℝ):ℂ)*z ≠ 0 := by
    have hl : 0 ≤ 1-1/W := sub_nonneg.mpr ((div_le_one hw').mpr hw)
    have hi : 0 < ‖1-((1-1/W:ℝ):ℂ)*z‖^2 := by
      unfold z
      rw [norm_one_sub_sq,show 1-(1-1/W) = 1/W by ring]
      positivity
    exact fun he => by rw [he] at hi; simp at hi
  have hn := two_rectangular_overlaps hd hH h0 ht ha₁ ha hs u b k
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2)
    (sq_nonneg ‖z+(W:ℂ)*(1-z)‖)
  have hD : ‖z+(W:ℂ)*(1-z)‖^2 = 1+W*(W-1)*Dk k^2 := by
    simpa only [Complex.ofReal_one,one_mul,one_pow] using phase_norm 1 W k
  rw [←mul_pow,←norm_mul,clear_phase z W (rowVariance d a s) u b (Dk k^2) hw' hz,hD,
    phase_norm A B k] at hu
  exact hu

/-- The symmetric specialization has height one. -/
theorem square_two_overlaps (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {s : ℕ} (hs : 1 ≤ s) (u b k : ℝ) :
    let W := Wu s u
    let A := 1+2*b*u*gam d s/W*Dk k^2
    let B := W-gam d s
    A^2+B*(B-A)*Dk k^2 ≤
      (1+W*(W-1)*Dk k^2)*(∫ ω, Real.sqrt (1+b^2*ω^2) ∂Sk q k)^2 := by
  simpa only [rowDenom_one,rowVariance_one hd] using
    square_rectangular_overlaps hd hH h0 ht le_rfl (show 1 ≤ d by omega) hs u b k

end Kpz.Profile.Optical
