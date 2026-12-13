import Kpz.Profile.ScatterStripStep
import Kpz.Profile.ScatterStripOrbit

/-!
# Rational dependence of the normalized strip exchange

A pair of rectangles of width s needs at most 2ds transfers from
its highest vector. The resulting common denominator has degree at
most quadratic in s at fixed defining dimension d.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound

namespace Kpz.Profile.Scatter

def stripDegree (d s : ℕ) := 2*(d*s)*((poles d s).card+1)

def stripDen (d s : ℕ) (w : ℂ) := poleProduct (poles d s) w ^ (2*(d*s))

namespace RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {d a s : ℕ} [NeZero d] {I : Set ℝ} {z : ℝ → ℂ}
  (R : RectangleModule ι d a s) (ha₀ : 1 ≤ a) (ha : a < d)

lemma centered_step (p : Transfer d a) : R.centered p.src p.dst = R.step p := by
  have h : p.src ≠ p.dst := fun h => p.inside.not_ge (h.symm ▸ p.outside)
  rw [centered, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero, sub_zero]
  rfl

lemma strip_polynomial_pair (hz : PolyBound 1 z) (hI : ∀ t ∈ I, |(z t).re| < 1)
    (L M : List (Transfer d a)) : pairVector (R.create L) (R.create M) ∈
      polynomialOrbit I (fun t => poleProduct (poles d s) (z t))
        (fun t => R.stripMatrix ha₀ ha (z t)) ((poles d s).card+1) (L.length+M.length) := by
  induction L with
  | nil =>
    rw [R.create_nil,List.length_nil,zero_add]
    induction M with
    | nil =>
      rw [R.create_nil,List.length_nil]
      exact polynomialOrbit_top fun t ht => (R.strip_spec ha₀ ha (hI t ht)).highest
    | cons p M ih =>
      obtain ⟨_,B,_,hB,he⟩ := R.step_matrices ha₀ ha hz hI p.src p.dst
      rw [R.create_cons, ← pairVector_site, ← R.centered_step, List.length_cons]
      exact polynomialOrbit_step hB (fun t ht => (he t ht).2) ih
  | cons p L ih =>
    obtain ⟨A,_,hA,_,he⟩ := R.step_matrices ha₀ ha hz hI p.src p.dst
    rw [R.create_cons, ← pairVector_aux, ← R.centered_step, List.length_cons,
      Nat.add_right_comm L.length 1]
    exact polynomialOrbit_step hA (fun t ht => (he t ht).1) ih

lemma strip_polynomial (hz : PolyBound 1 z) (hI : ∀ t ∈ I, |(z t).re| < 1) :
    ∃ A : ℝ → Matrix (ι × ι) (ι × ι) ℂ, MatrixBound (stripDegree d s) A ∧
      ∀ t ∈ I, A t = stripDen d s (z t) • R.stripMatrix ha₀ ha (z t) := by
  let K := polynomialOrbit I (fun t => poleProduct (poles d s) (z t))
    (fun t => R.stripMatrix ha₀ ha (z t)) ((poles d s).card+1) (2*(d*s))
  have hp (L M : List (Transfer d a)) : pairVector (R.create L) (R.create M) ∈ K := by
    by_cases hL : R.create L = 0
    · change tensorLeft _ (R.create L) ∈ K
      rw [hL, map_zero]
      exact K.zero_mem
    by_cases hM : R.create M = 0
    · change tensorRight _ (R.create M) ∈ K
      rw [hM, map_zero]
      exact K.zero_mem
    exact polynomialOrbit_mono ((poleProduct_bound _ hz).mono (Nat.le_succ _))
      (R.strip_polynomial_pair ha₀ ha hz hI L M) (by
        rw [two_mul]
        exact Nat.add_le_add (R.length_bound ha.le hL) (R.length_bound ha.le hM))
  apply polynomialOrbit_matrix (I := I) (D := fun t => poleProduct (poles d s) (z t))
    (V := fun t => R.stripMatrix ha₀ ha (z t)) (k := (poles d s).card+1) (n := 2*(d*s))
  refine product_basis_full (K := K) ?_
  intro u v
  have hl : R.creations ≤ K.comap (tensorLeft v) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨L,rfl⟩
    have hr : R.creations ≤ K.comap (tensorRight (R.create L)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨M,rfl⟩
      exact hp L M
    exact hr (R.mem_creations v)
  exact hl (R.mem_creations u)

end RectangleModule
end Kpz.Profile.Scatter
