module

public import Kpz.Profile.WaveSquareCircle
public import Mathlib.Analysis.Normed.Lp.lpHolder

/-!
# The two halves of the Fourier basis

The nonnegative modes and the reversed negative modes give two
orthogonal copies of the Hilbert space of square summable sequences.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped lp InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Schur.HalfLine

open UniformColour.Certificate.Square.Circle


abbrev Seq := ℓ²(ℕ, ℂ)

def std : HilbertBasis ℕ ℂ Seq := .ofRepr (LinearIsometryEquiv.refl ℂ Seq)

section
variable {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

lemma test (v : HilbertBasis ι ℂ E) {x y : E}
    (h : ∀ i, ⟪v i, x⟫_ℂ = ⟪v i, y⟫_ℂ) : x = y :=
  by
    apply v.repr.injective
    apply lp.ext
    funext i
    simpa only [HilbertBasis.repr_apply_apply] using h i

lemma ext (v : HilbertBasis ι ℂ E) {T R : E →L[ℂ] F}
    (h : ∀ i, T (v i) = R (v i)) : T = R := by
  apply ContinuousLinearMap.ext
  intro x
  have hx := (v.hasSum_repr x).map T T.continuous
  have hy := (v.hasSum_repr x).map R R.continuous
  exact hx.unique (hy.congr_fun (fun i => by simp [h]))

variable [CompleteSpace E]

def lift {u : ℕ → E} (h : Orthonormal ℂ u) : Seq →L[ℂ] E :=
  h.orthogonalFamily.linearIsometry.toContinuousLinearMap

lemma lift_std {u : ℕ → E} (h : Orthonormal ℂ u) (n : ℕ) :
    lift h (std n) = u n := by
  have he : std n = lp.single 2 n 1 := std.repr_self n
  rw [he]
  change h.orthogonalFamily.linearIsometry _ = _
  rw [h.orthogonalFamily.linearIsometry_apply_single]
  exact one_smul ℂ _

end

def index (i : Fin 2) (n : ℕ) : ℤ := if i = 0 then n else -(n:ℤ)-1

lemma inject {i j : Fin 2} {n m : ℕ} :
    index i n = index j m ↔ i = j ∧ n = m := by
  unfold index
  split_ifs <;> omega

lemma index_all (j : ℤ) : ∃ i n, j = index i n := by
  by_cases h : 0 ≤ j
  · exact ⟨0, j.toNat, by simp [index,h]⟩
  · exact ⟨1, (-j-1).toNat, by simp only [index,one_ne_zero,ite_false]; omega⟩

def half (i : Fin 2) : Seq →L[ℂ] Space :=
  lift (basis.orthonormal.comp (index i) (fun _ _ h => (inject.mp h).2))

lemma half_std (i : Fin 2) (n : ℕ) : half i (std n) = basis (index i n) :=
  lift_std _ n

lemma projection (i j : Fin 2) (x : Seq) :
    adjoint (half i) (half j x) = if i = j then x else 0 := by
  have he : adjoint (half i) ∘L half j = if i = j then (1 : Op Seq) else 0 := by
    apply ext std
    intro n
    apply test std
    intro m
    rw [comp_apply,adjoint_inner_right,half_std,half_std,
      orthonormal_iff_ite.mp basis.orthonormal]
    by_cases hij : i = j <;> simp [inject,hij,orthonormal_iff_ite.mp std.orthonormal]
  rw [← comp_apply, he]
  split <;> rfl

def split : Splitting Seq Space where
  axis := half
  projection := projection
  reconstruct x := by
    apply test basis
    intro k
    obtain ⟨i,n,rfl⟩ := index_all k
    rw [← half_std,inner_sum]
    simp_rw [← adjoint_inner_left, projection]
    fin_cases i <;> simp

end Kpz.Profile.Schur.HalfLine
