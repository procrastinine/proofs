import Kpz.Yangian.Necessity
import Kpz.Yangian.RationalSquare
import Kpz.Yangian.SymplecticModel

/-!
# Classification of bonds on irreducible sites

The necessity argument uses Cartan products and restrictions to
Levi subdiagrams. For sufficiency the representation input is the
tensor-square data in the five families. The ratio equations, the
interaction, the Yang--Baxter identity and uniqueness then follow
from those data. No scattering phases or bond solutions occur
among the inputs.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type*} [Fintype I] [Fintype J] {R : RootBasis V I J}
    {T : Dynkin} {D : DiagramData R T} {v : One d} {f : Fin T.rank → ℕ}

namespace Dynkin

/-- The input for a cominuscule power is the list of constituent
highest weights in the orthogonal root coordinates. -/
def RectangleData (V : Rep G (Fin d)) (p : ℕ) : Prop :=
  ∃ n a l, ∃ S : TensorSquare V (Fin n),
    ∃ M : RectangleWeights S.pair p p (Fin a) (Fin l),
      S.pair.Based M.highest (fun w => w ⬝ᵥ w ≤ 2)

/-- Tensor-square data, specified only on the represented weight.
A nonzero multiple of a cominuscule weight uses the first clause.
The remaining clauses concern single fundamental weights. -/
structure Squares (T : Dynkin) (V : Rep G (Fin d)) (f : Fin T.rank → ℕ) : Prop where
  rectangle : ∀ i, 0 < f i → f = Pi.single i (f i) → T.mark (i.val+1) = 1 →
    RectangleData V (f i)
  spinor : ∀ r, T = .B r → ∀ i : Fin T.rank, i.val+1 = r → f = Pi.single i 1 →
    ∃ S : TensorSquare V (Fin (r+1)), Nonempty (SpinorSquare S)
  symplectic : ∀ r, T = .C r → ∀ i : Fin T.rank, f = Pi.single i 1 →
    ∃ n l m, ∃ S : TensorSquare V (Fin n), Nonempty (SymplecticModel S r (i.val+1) l m)
  exceptional_F : T = .F4 → ∀ i : Fin T.rank, i.val+1 = 4 → f = Pi.single i 1 →
    ∃ S : TensorSquare V (Fin 5), Nonempty (Kpz.Yangian.F4.Square S)
  exceptional_G : T = .G2 → ∀ i : Fin T.rank, i.val+1 = 1 → f = Pi.single i 1 →
    ∃ S : TensorSquare V (Fin 4), Kpz.Yangian.G2.Square S

lemma other_cases {i p : ℕ} (hp : T.Listed i p) (hm : T.mark i ≠ 1) :
    p = 1 ∧ ((∃ r, T = .B r ∧ i = r) ∨ (∃ r, T = .C r) ∨
      T = .F4 ∧ i = 4 ∨ T = .G2 ∧ i = 1) := by
  cases T <;> simp [Listed,mark] at * <;> omega

theorem Squares.construct [NeZero d] (X : T.Squares V f) (hV : 0 < V.cT) (hf : T.InTable f) :
    Nonempty (RationalSquare V) := by
  obtain ⟨i,hi,he,hp⟩ := hf
  by_cases hm : T.mark (i.val+1) = 1
  · obtain ⟨_,_,_,S,M,hh⟩ := X.rectangle i hi he hm
    exact RationalSquare.of_chart (M.ofHighest hV.ne' hh).matches_spectrum
  obtain ⟨h₁,hs⟩ := other_cases hp hm
  rw [h₁] at he
  rcases hs with ⟨r,hT,hr⟩ | ⟨r,hT⟩ | ⟨hT,hr⟩ | ⟨hT,hr⟩
  · obtain ⟨S,⟨M⟩⟩ := X.spinor r hT i hr he
    exact RationalSquare.of_chart M.matches_spectrum
  · obtain ⟨_,_,_,S,⟨M⟩⟩ := X.symplectic r hT i he
    obtain ⟨Q⟩ := M.square hV
    exact RationalSquare.of_chart Q.matches_spectrum
  · obtain ⟨S,⟨M⟩⟩ := X.exceptional_F hT i hr he
    exact RationalSquare.of_chart (Kpz.Yangian.F4.chart M)
  obtain ⟨S,M⟩ := X.exceptional_G hT i hr he
  exact RationalSquare.of_chart (Kpz.Yangian.G2.chart M)

end Dynkin

section Classification

variable [NeZero d] (hV : 0 < V.cT) (H : D.HighestWeight f v) (P : D.HasProducts f v)
    (L : D.HasRestrictions f v) (F : T.ThirdModel V f) (X : T.Squares V f)

include hV H P L F X

/-- The exact table of irreducible highest weights passing the test,
for each prescribed nonzero coefficient and each nonzero spin
direction. In the convention using the full spin difference, the
coefficient is twice σ. -/
theorem sites_iff {σ : ℝ} {y : Fin N → ℝ} (hσ : σ ≠ 0) (hy : y ≠ 0) :
    (∃ h : Two d, Invariant V h ∧ hᴴ = h ∧ Test V h σ (V.act y)) ↔ T.InTable f := by
  constructor
  · rintro ⟨h,hi,hh,ht⟩
    exact ht.in_table hi hh hV hy hσ H P L F
  intro hf
  obtain ⟨Q⟩ := X.construct hV hf
  exact ⟨Q.interaction σ 0,(Q.classify hy).mpr ⟨0,rfl⟩⟩

/-- Every solution is an affine transform of a normalized rational
interaction. The chosen square works at every coefficient, acting
in all directions simultaneously. -/
theorem Test.rational_classification {h : Two d} {σ : ℝ} {y : Fin N → ℝ}
    (ht : Test V h σ (V.act y)) (hi : Invariant V h) (hh : hᴴ = h)
    (hy : y ≠ 0) (hσ : σ ≠ 0) :
    T.InTable f ∧ ∃ Q : RationalSquare V, ∃ μ : ℝ, h = Q.interaction σ μ := by
  have hf := ht.in_table hi hh hV hy hσ H P L F
  obtain ⟨Q⟩ := X.construct hV hf
  exact ⟨hf,Q,(Q.classify hy).mp ⟨hi,hh,ht⟩⟩

end Classification

end Kpz.Yangian
