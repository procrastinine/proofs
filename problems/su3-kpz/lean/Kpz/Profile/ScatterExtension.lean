import Kpz.Profile.ScatterPackets
import Kpz.Profile.CoherentPair

/-!
# From one and two auxiliary spaces to an arbitrary product

A normalized coherent resolution on each row and the exchange equation
on each interacting pair suffice. Lifting an operator through a unital
star homomorphism preserves its quadratic identity and its exchange law.
For independent rows the remaining identities follow from the tensor
product construction.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

section TwoPoint

variable {d ι κ : Type} [Fintype d] [DecidableEq d]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma extend_quadratic {Z : Matrix d d (Matrix ι ι ℂ)} {u : ℝ} (h : TwoPoint Z u)
    (f : Matrix ι ι ℂ →ₐ[ℂ] Matrix κ κ ℂ) (hf : ∀ A, (f A)ᴴ = f Aᴴ) :
    TwoPoint (f.mapMatrix Z) u where
  herm i j := by
    change (f (Z i j))ᴴ = f (Z j i)
    rw [hf, h.herm]
  square := by rw [← map_mul, h.square, map_smul, map_one]

end TwoPoint

section Algebra

variable {d ι κ : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {N : ℝ} {a b : RowLabel}
  (f : Matrix ι ι ℂ →ₐ[ℂ] Matrix κ κ ℂ)
  (hf : ∀ A, (f A)ᴴ = f Aᴴ)

lemma Rectangle.ext {R S : Rectangle ι d N a} (ha : R.height = S.height)
    (hz : R.Z = S.Z) : R = S := by
  cases R
  cases S
  congr

/-- The same spin acting on a larger register. -/
def Rectangle.extend (R : Rectangle ι d N a) (f : Matrix ι ι ℂ →ₐ[ℂ] Matrix κ κ ℂ)
    (hf : ∀ A, (f A)ᴴ = f Aᴴ) : Rectangle κ d N a where
  height := R.height
  height_le := R.height_le
  Z := f.mapMatrix R.Z
  quadratic := extend_quadratic R.quadratic f hf

lemma Rectangle.extend_factor (R : Rectangle ι d N a) (z : ℂ) :
    (R.extend f hf).factor z = f.mapMatrix (R.factor z) := by
  rw [factor, factor, map_add, map_smul, map_smul, map_one]
  rfl

lemma Intertwines.map {U : Matrix ι ι ℂ} {A B : Matrix d d (Matrix ι ι ℂ)}
    (h : Intertwines U A B) :
    Intertwines (f U) (f.mapMatrix A) (f.mapMatrix B) := by
  intro i j
  change f U * f (A i j) = f (B i j) * f U
  rw [← map_mul, ← map_mul, h]

lemma RLL.extend {U : Matrix ι ι ℂ} {A : Rectangle ι d N a} {B : Rectangle ι d N b}
    (h : RLL U A B) :
    RLL (f U) (A.extend f hf) (B.extend f hf) := by
  constructor <;>
    simp only [Rectangle.extend_factor, ← map_mul]
  · exact h.zero.map f
  · exact h.one.map f

end Algebra

variable {α d : Type} [Fintype α] [DecidableEq α] [Fintype d] [DecidableEq d] [Nonempty d]
  {I : α → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
  {ν : α → Measure (Plane d)} [∀ i, IsProbabilityMeasure (ν i)]
  {s : α → RowLabel} {N : ℝ} {i j : α}
  (R : ∀ i, Rectangle (I i) d N (s i))

def register : ∀ i, Rectangle (∀ k, I k) d N (s i) :=
  fun i => (R i).extend (localFactor I i) (localFactor_adjoint I i)

lemma register_moments (C : ∀ i, Coherent (I i) (Plane d) (ν i))
    (h : ∀ i, ∀ᵐ p ∂ν i, (R i).moment (C i) p p) :
    Moments (Coherent.tensor C) (register R) := by
  intro i
  filter_upwards [(measurePreserving_eval ν i).quasiMeasurePreserving.ae (h i)] with p hp
  unfold Rectangle.moment
  have he : (Coherent.tensor C).expectation (register R i).Z p =
      (C i).expectation (R i).Z (p i) := by
    ext x y
    exact Coherent.tensor_moment I C p i ((R i).Z x y)
  rw [he]
  exact hp

def pairFirst (A : Rectangle (I i) d N (s i)) (j : α) :
    Rectangle (I i × I j) d N (s i) :=
  A.extend (auxHom _ _) conjTranspose_auxHom

def pairSecond (i : α) (B : Rectangle (I j) d N (s j)) :
    Rectangle (I i × I j) d N (s j) :=
  B.extend (siteHom _ _) conjTranspose_siteHom

lemma register_pair (h : i ≠ j) {U : unitaryGroup (I i × I j) ℂ}
    (he : RLL U.val (pairFirst (R i) j) (pairSecond i (R j))) :
    QuantumExchange (register R) i j (pairUnitary I h U).val := by
  constructor
  · have h₁ : (pairFirst (R i) j).extend (pairHom I h) (pairHom_adjoint I h) = register R i := by
      have hz : ((pairFirst (R i) j).extend (pairHom I h) (pairHom_adjoint I h)).Z =
          (register R i).Z := by
        apply Matrix.ext
        intro x y
        exact pairHom_left I h ((R i).Z x y)
      exact Rectangle.ext rfl hz
    have h₂ : (pairSecond i (R j)).extend (pairHom I h) (pairHom_adjoint I h) =
        register R j := by
      have hz : ((pairSecond i (R j)).extend (pairHom I h) (pairHom_adjoint I h)).Z =
          (register R j).Z := by
        apply Matrix.ext
        intro x y
        exact pairHom_right I h ((R j).Z x y)
      exact Rectangle.ext rfl hz
    rw [← h₁, ← h₂]
    exact he.extend (pairHom I h) (pairHom_adjoint I h)
  intro k hki hkj x y
  exact pairHom_other I h hki hkj U.val ((R k).Z x y)

end Kpz.Profile.Scatter
