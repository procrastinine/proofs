module

public import Squeezing.PairRegression

@[expose] public section

/-!
# A quantitative perturbation of a quadratic spin readout
-/

noncomputable section
namespace Squeezing.PairNoise
open Filter
open scoped Topology

open ChainOperators Conjecture Mixed MixedNoise OAT
open scoped InnerProductSpace

variable {n : ℕ} {ρ : Op (n+2)} {s D e : ℝ}

/-- D is the normalized variance in the single-singlet sector, e
bounds the remaining error in the normalized spin action. The parameter
s is the coherent angular response, so the reference angle is s/N. -/
structure Comparison (ρ : Op (n+2)) (s D e : ℝ) : Prop where
  centered : Centered ρ
  positive : 0 ≤ D
  shear : |cross ρ - Mixed.shear n 1 (s/particles n)| ≤ e
  residual : |Real.sqrt (spinDet ρ) -
    Real.sqrt (Mixed.determinant n 1 (s/particles n)+D)| ≤ e

namespace Comparison

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A comparison of the spin actions suffices. The hypothesis on the
error vector does not involve subtracting the two covariance entries. -/
theorem of_vectors (hc : Centered ρ) (z y y₀ u : V) (hz : ‖z‖=1)
    (hy : ‖y‖^2 = secondY ρ) (hb : fit z y = cross ρ)
    (hv : ‖y₀‖^2 = 1 + Mixed.excess n 1 (s/particles n))
    (hs : fit z y₀ = Mixed.shear n 1 (s/particles n))
    (hu : fit z u = 0) (hw : fit y₀ u = 0) (hD : ‖u‖^2 = D)
    (he : ‖y-(y₀+u)‖ ≤ e) : Comparison ρ s D e := by
  obtain ⟨h₁,h₂⟩ := regression hz hu hw y
  rw [hb,hs] at h₁
  rw [noise,noise,hy,hv,hb,hs,hD] at h₂
  exact ⟨hc,(sq_nonneg _).trans_eq hD,h₁.trans he,h₂.trans he⟩

theorem err_nonneg (h : Comparison ρ s D e) : 0 ≤ e :=
  (abs_nonneg _).trans h.shear

end Comparison

/-- The normalizing variance in the relative asymptotic. -/
def bending (n : ℕ) (s : ℝ) := s^6/(6*particles n^2)
def prediction (n : ℕ) (s D : ℝ) := 1+bending n s+D

theorem bending_nonneg (n : ℕ) (s : ℝ) : 0 ≤ bending n s := by
  unfold bending; positivity

theorem prediction_lower (n : ℕ) (s D : ℝ) : 1+D ≤ prediction n s D :=
  add_le_add_left (le_add_of_nonneg_right (bending_nonneg n s)) _

theorem prediction_pos (n : ℕ) (s : ℝ) (hD : 0 ≤ D) : 0 < prediction n s D :=
  lt_of_lt_of_le (by positivity) (prediction_lower n s D)

theorem add_noise {a y d : ℝ} (hy : 0 < y) (hd : 0 ≤ d) :
    |(a+d)/(y+d)-1| ≤ |a/y-1| := by
  rw [div_sub_one (by positivity : y+d ≠ 0),div_sub_one hy.ne',
    add_sub_add_right_eq_sub,abs_div,abs_div,abs_of_pos hy,abs_of_pos (by positivity : 0 < y+d)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hy (le_add_of_nonneg_right hd)

theorem normalized_root {a b d w : ℝ} (hd : 0 ≤ d) (hw : 1+d ≤ w)
    (h : |Real.sqrt a-Real.sqrt b| ≤ e) :
    |Real.sqrt (a/w)-Real.sqrt (b/w)| ≤ e/Real.sqrt (1+d) := by
  have hp : 0 < w := lt_of_lt_of_le (by positivity) hw
  rw [Real.sqrt_div' _ hp.le,Real.sqrt_div' _ hp.le,←sub_div,abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have he := (abs_nonneg _).trans h
  gcongr

end Squeezing.PairNoise
