import Kpz.Profile.WaveExchangeFactors
import Kpz.Profile.ScatterFourPairs

/-!
# Exact normalized exchange trace at every real shift in the strip
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Filter Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator Topology Kronecker ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d a s t : ℕ}


open Kpz.Rows.Gate Cells

lemma MatrixBound.tau {n : ℕ} {M : ℝ → Matrix κ κ ℂ} (h : MatrixBound n M) :
    PolyBound n (fun t => tauA (M t)) :=
  (PolyBound.sum (F := fun i t => M t i i) fun i => h i i).const_mul _

namespace RectangleModule
variable [NeZero d] (R : RectangleModule κ d a s) (ha₀ : 1 ≤ a) (ha : a < d)

lemma compressed_polynomial :
    ∃ n : ℕ, ∃ D : ℝ → Matrix κ κ ℂ, MatrixBound n D ∧ ∀ x : ℝ, |x| < 1 →
      D x = stripDen d s x • R.compressTop (R.stripMatrix ha₀ ha x) := by
  obtain ⟨A,hA,he⟩ := R.strip_polynomial ha₀ ha PolyBound.parameter
    (I := {t : ℝ | |t| < 1}) (fun _ h => h)
  refine ⟨0+stripDegree d s+0, fun x => R.compressTop (A x),
    ((MatrixBound.const (n := 0) (topColumn κ R.ξ)ᴴ).mul hA).mul (MatrixBound.const _),?_⟩
  intro x hx
  dsimp only
  rw [he x hx,compressTop,Matrix.mul_smul,Matrix.smul_mul,compressTop]

lemma strip_trace_card {x : ℝ} (hx : |x| < 1) :
    (tauA (R.stripMatrix ha₀ ha x) * (rectangleCard ha.le s:ℂ)) * (Cells.block s a 0 x:ℂ) =
      (Cells.block s a (d-a) x:ℂ) := by
  obtain ⟨n,D,hD,h⟩ := R.compressed_polynomial ha₀ ha
  have ht (t : ℝ) (ht : stripDen d s t ≠ 0) :=
    R.extend_equation hD (fun z hz => ⟨_,R.strip_equation ha₀ ha (z := z) hz,h z hz⟩) t ht
  have he : ∀ t : ℝ, tauA (D t) * (rectangleCard ha.le s:ℂ) * (Cells.block s a 0 t:ℂ) =
      stripDen d s t * (Cells.block s a (d-a) t:ℂ) := by
    apply PolyBound.on_tail ((hD.tau.mul_const _).mul (poly s a 0))
      ((stripDen_poly d s).mul (poly s a (d-a)))
    filter_upwards [R.integral_trace ha.le,stripDen_large d s,card_identity ha.le s]
      with m hm hn hi
    have hh := ht (m:ℝ) hn
    rw [Complex.ofReal_natCast] at hh
    have hv := hm _ hh
    rw [Complex.ofReal_natCast] at hn
    rw [tauA_smul] at hv
    have hv' : tauA (D m) * (rectangleCard ha.le s:ℂ) = stripDen d s (m:ℝ) *
        ((rectangleCard ha.le (m+s):ℂ) / (rectangleCard ha.le m:ℂ)) := by
      have h₁ : (rectangleCard ha.le s:ℂ) ≠ 0 := by exact_mod_cast (rectangleCard_pos _ _).ne'
      have h₂ : (rectangleCard ha.le m:ℂ) ≠ 0 := by exact_mod_cast (rectangleCard_pos _ _).ne'
      rw [Complex.ofReal_natCast]
      field_simp at hv ⊢
      exact hv
    rw [hv',mul_assoc,hi]
  have hM : R.InvariantPair R (R.stripMatrix ha₀ ha x) := (R.strip_raw ha₀ ha (z := x) hx).total
  specialize he x
  rw [h x hx,tauA_smul,hM.trace,mul_assoc, mul_assoc] at he
  rw [mul_assoc]
  exact mul_left_cancel₀ (stripDen_small hx) he

/-- The normalized trace is a ratio of four elementary products. It is
independent of the matrix realization of the two identical rectangles. -/
theorem strip_trace {x : ℝ} (hx : |x| < 1) :
    tauA (R.stripMatrix ha₀ ha x) =
      ((Cells.block s a (d-a) x * Cells.block s a 0 0 / (Cells.block s a 0 x * Cells.block s a (d-a) 0):ℝ):ℂ) := by
  have h₀ := R.strip_trace_card ha₀ ha (x := 0) (by simp)
  rw [Complex.ofReal_zero,R.strip_zero,tauA_one,one_mul] at h₀
  have hp (b : ℕ) (t : ℝ) (h : |t| < 1) : (Cells.block s a b t:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Cells.positive _ _ _ h).ne'
  rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_mul,
    eq_div_iff (mul_ne_zero (hp 0 x hx) (hp _ 0 (by simp))),← h₀]
  have he := R.strip_trace_card ha₀ ha hx
  rw [← he]
  ring

end RectangleModule


end Kpz.Profile.Scatter
