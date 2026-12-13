module

public import Mbl.Localization.SpectralTest
public import Mbl.Localization.Sections

/-!
# Polynomial dependence of the spectral separation test

The test is evaluated over an arbitrary commutative ring. A change
of ring therefore lets us evaluate first in the polynomial ring and
then at the observed field value. This argument never needs a choice
of eigenvectors depending measurably on the fields.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix MeasureTheory
open scoped ENNReal

namespace Generic

variable {K R T : Type*} [Fintype K] [DecidableEq K] [CommRing R] [CommRing T]

section

variable (f : R →+* T) (H D : Matrix K K R)

private lemma trace_map (A : Matrix K K R) :
    f (trace A) = trace (f.mapMatrix A) := by
  simp [trace, RingHom.mapMatrix_apply]

lemma map_powersGram : f.mapMatrix (powersGram H) = powersGram (f.mapMatrix H) := by
  ext i j
  change f (trace (H ^ degree i * H ^ degree j)) = _
  rw [trace_map, map_mul, map_pow, map_pow]
  rfl

lemma map_moments : f ∘ moments H D = moments (f.mapMatrix H) (f.mapMatrix D) := by
  ext i
  change f (trace (H ^ degree i * D)) = _
  rw [trace_map, map_mul, map_pow]
  rfl

private lemma map_action (A : Matrix K K R) (v : K → R) (i : K) :
    f ((A *ᵥ v) i) = (f.mapMatrix A *ᵥ (f ∘ v)) i := by
  simp [mulVec, dotProduct, RingHom.mapMatrix_apply]

private lemma map_scaled (A : Matrix K K R) (t : R) :
    f.mapMatrix (t • A) = f t • f.mapMatrix A := by
  ext i j
  simp [RingHom.mapMatrix_apply]

lemma map_dephase :
    f.mapMatrix (dephase H D) = dephase (f.mapMatrix H) (f.mapMatrix D) := by
  simp only [dephase, map_sum, map_scaled, map_action, RingHom.map_adjugate,
    map_powersGram, map_moments, map_pow]

lemma map_test :
    f (separationTest H D) = separationTest (f.mapMatrix H) (f.mapMatrix D) := by
  simp only [separationTest, map_mul, RingHom.map_det, map_powersGram, map_dephase]

end

section

variable {X : Type*} [TopologicalSpace X] {H D : X → Matrix K K ℂ}

lemma continuous_gram (hh : Continuous H) :
    Continuous (fun x => powersGram (H x)) :=
  continuous_matrix fun i j => ((hh.pow (degree i)).mul (hh.pow (degree j))).matrix_trace

lemma continuous_moments (hh : Continuous H) (hd : Continuous D) :
    Continuous (fun x => moments (H x) (D x)) :=
  continuous_pi fun i => ((hh.pow (degree i)).mul hd).matrix_trace

lemma continuous_dephase (hh : Continuous H) (hd : Continuous D) :
    Continuous (fun x => dephase (H x) (D x)) := by
  have ht := (continuous_gram hh).matrix_adjugate.matrix_mulVec (continuous_moments hh hd)
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp ht).smul (hh.pow _)

lemma continuous_test (hh : Continuous H) (hd : Continuous D) :
    Continuous (fun x => separationTest (H x) (D x)) :=
  (continuous_gram hh).matrix_det.mul (continuous_gram (continuous_dephase hh hd)).matrix_det

end

variable {I : Type*} [DecidableEq I] {S : Finset I}
    {H D : (I → ℝ) → Matrix K K ℂ}

/-- Separately polynomial matrix entries with no dependence requirements
outside the random region. -/
def MatrixLines (S : Finset I) (H : (I → ℝ) → Matrix K K ℂ) : Prop :=
  ∀ i ∈ S, ∀ x, ∃ P : Matrix K K (Polynomial ℂ),
    ∀ t : ℝ, H (Function.update x i t) = (Polynomial.evalRingHom (t : ℂ)).mapMatrix P

lemma MatrixLines.test (hh : MatrixLines S H) (hd : MatrixLines S D) :
    OnLines S (fun x => separationTest (H x) (D x)) := by
  intro i hi x
  obtain ⟨P, hp⟩ := hh i hi x
  obtain ⟨Q, hq⟩ := hd i hi x
  refine ⟨separationTest P Q, fun t => ?_⟩
  simp only [hp, hq, ← map_test]
  rfl

lemma matrixLines_of_affine
    (h : ∀ i ∈ S, ∀ x, ∃ A B : Matrix K K ℂ,
      ∀ t : ℝ, H (Function.update x i t) = A + (t : ℂ) • B) :
    MatrixLines S H := by
  intro i hi x
  obtain ⟨A, B, hab⟩ := h i hi x
  let P : Matrix K K (Polynomial ℂ) :=
    Matrix.of fun u v => Polynomial.C (A u v) + Polynomial.X * Polynomial.C (B u v)
  refine ⟨P, fun t => ?_⟩
  rw [hab]
  ext u v
  change _ = Polynomial.eval (t : ℂ) (Polynomial.C (A u v) + Polynomial.X * Polynomial.C (B u v))
  simp
  exact mul_comm _ _

end Generic

end Mbl.Localization
