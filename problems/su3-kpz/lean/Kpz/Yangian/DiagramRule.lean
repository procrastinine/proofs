import Kpz.Yangian.SupportedRay
import Kpz.Yangian.CartanCriterion
import Kpz.Yangian.DiagramRows
import Kpz.Yangian.DiagramExceptional
import Kpz.Yangian.F4Obstruction
import Kpz.ThermalCurrent.VertexRayExceptional

/-!
# A rule in simple-root coordinates for all compact simple Lie images

Read the mark and the squared root length at the supported node.
An inner short node of F₄ is the only short fundamental excluded.
The criterion uses the diagram of the given representation and
does not require any tensor-square decompositions as inputs.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent
open Kpz.ThermalCurrent.ShortRoot Kpz.ThermalRegister.Casimir
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.SimpleRoots

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K} {ρ : I → ℝ}
    {v : One d} {x : Matrix (Fin d) Unit ℂ} {i : K} {f : K → ℕ}

def InnerShortF4 (D : SimpleRoots R K) (i : K) : Prop :=
  ∃ p w y, D.Arms p i w y 2 2 ∧ D.sq p = 2 ∧ D.sq i = 1

def Allowed (D : SimpleRoots R K) (f : K → ℕ) : Prop :=
  ∃ i, 0 < f i ∧ (∀ j, j ≠ i → f j = 0) ∧
    (D.m i D.θ = 1 ∨ (f i = 1 ∧ D.sq i < 2 ∧ ¬ D.InnerShortF4 i))

def ShortHighest (R : RootBasis V I J) (x : Matrix (Fin d) Unit ℂ) : Prop :=
  (∃ e : Fin 6 ≃ J, G2Table.data.Realized R e ∧ R.HighestColumn (R.rootWeight (e 3)) x) ∨
  (∃ e : Fin 24 ≃ J, F4Table.data.Realized R e ∧ R.HighestColumn (R.rootWeight (e 0)) x)

variable [NeZero d] [DecidableEq K]

lemma InnerShortF4.obstruction (h : D.InnerShortF4 i) (fr : RootFrame R ρ)
    (full : FullRank R.rootWeight) (H : D.HighestWeight (Pi.single i 1) v)
    (hx : R.HighestColumn H.ν x) : ¬ R.Commuting := by
  obtain ⟨p,w,y,h,hp,hq⟩ := h
  have B := h.f4_based fr hp hq
  obtain ⟨E,hg,hh⟩ := B.equivalence fr full
  have he' : Function.Injective TypeF4.index := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  have hz := B.sum_pair full he' hg hh (a₀:=2) (i₀:=0) (j₀:=23) H (by decide)
  exact RootBasis.LongSplit.f4_obstruction hg fr (hz ▸ hx)

lemma HighestWeight.allowed (H : D.HighestWeight f v) (fr : RootFrame R ρ)
    (full : FullRank R.rootWeight) (hx : R.HighestColumn H.ν x)
    (hz : ∀ j k, ∃ z : ℤ, 2 * (R.rootWeight j ⬝ᵥ R.rootWeight k) =
      z * (R.rootWeight j ⬝ᵥ R.rootWeight j))
    (hc : R.Commuting) : D.Allowed f := by
  obtain ⟨i,hi,hf,hm⟩ := H.direct_support fr hc
  refine ⟨i,hi,fun j hj => by simpa only [Pi.single_eq_of_ne hj] using congrFun hf j,?_⟩
  by_cases he : D.m i D.θ = 1
  · exact Or.inl he
  have h₁ := hm.resolve_right he
  have hs : D.sq i < 2 := lt_of_le_of_ne (fr.short _) fun e =>
    he (H.long_mark fr hc hi e (hz _))
  refine Or.inr ⟨h₁,hs,?_⟩
  rw [h₁] at hf
  subst f
  exact fun h => (h.obstruction fr full H hx) hc

theorem HighestWeight.short_cases (H : D.HighestWeight (Pi.single i 1) v)
    (fr : RootFrame R ρ) (full : FullRank R.rootWeight)
    (hx : R.HighestColumn H.ν x) (hs : D.sq i < 2) (hn : ¬ D.InnerShortF4 i) :
    (GradedSite V ∧ Nonempty (RationalSquare V)) ∨ ShortHighest R x := by
  rcases H.short_rows fr full hx hs with h | ⟨p,q,w,y,h,hp,hq,he⟩ | ⟨p,q,w,y,h,hp,hq,he⟩
  · exact Or.inl h
  · rcases he with rfl|he
    · exact (hn ⟨p,w,y,h,hp,hq⟩).elim
    have B := h.f4_based fr hp hq
    obtain ⟨E,hg,hh⟩ := B.equivalence fr full
    have he' : Function.Injective TypeF4.index := by
      intro a b
      fin_cases a <;> fin_cases b <;> decide
    subst i
    have hz := B.single full he' hg hh (a₀:=3) (i₀:=0) H (by decide)
    exact Or.inr (Or.inr ⟨E,hg,by rwa [← hz]⟩)
  have B := h.g2_based hp hq
  obtain ⟨E,hg,hh⟩ := B.equivalence fr full
  have he' : Function.Injective TypeG2.index := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  subst i
  have hz := B.single full he' hg hh (a₀:=0) (i₀:=3) H (by decide)
  exact Or.inr (Or.inl ⟨E,hg,by rwa [← hz]⟩)

theorem ShortHighest.rational (fr : RootFrame R ρ) (h : ShortHighest R x) :
    Nonempty (RationalSquare V) := by
  rcases h with ⟨e,he,hx⟩|⟨e,he,hx⟩
  · obtain ⟨Q,_⟩ := g2_regular fr e he hx
    exact ⟨Q⟩
  obtain ⟨Q,_⟩ := f4_regular fr e he hx
  exact ⟨Q⟩

theorem HighestWeight.allowed_square (H : D.HighestWeight f v) (fr : RootFrame R ρ)
    (full : FullRank R.rootWeight) (hx : R.HighestColumn H.ν x)
    (hd : ∀ i j, D.m i j ≤ D.m i D.θ) (ha : D.Allowed f) :
    Nonempty (RationalSquare V) := by
  obtain ⟨i,hi,hs,hm⟩ := ha
  have hf : f = Pi.single i (f i) := by
    ext j
    by_cases hj : j = i
    · simp [hj]
    simp [hj,hs j hj]
  rcases hm with h|⟨h₁,hh,hn⟩
  · obtain ⟨_,_,p,_⟩ := H.powerRay fr full hx hi hf (fun j => (hd i j).trans_eq h)
    exact p.rational
  rw [h₁] at hf
  subst f
  rcases H.short_cases fr full hx hh hn with h|h
  · exact h.2
  exact h.rational fr

/-- The diagram, the Cartan test for a single choice of positive roots
and the existence of a physical rational square give equivalent criteria. -/
theorem HighestWeight.diagram_criterion [NeZero N] (H : D.HighestWeight f v)
    (hV : 0 < V.cT) (fr : RootFrame R ρ)
    (full : FullRank R.rootWeight) (hx : R.HighestColumn H.ν x)
    (hd : ∀ i j, D.m i j ≤ D.m i D.θ)
    (hz : ∀ j k, ∃ z : ℤ, 2 * (R.rootWeight j ⬝ᵥ R.rootWeight k) =
      z * (R.rootWeight j ⬝ᵥ R.rootWeight j)) :
    (D.Allowed f ↔ Nonempty (RationalSquare V)) ∧ (R.Commuting ↔ D.Allowed f) := by
  have h₁ := H.allowed fr full hx hz
  have h₂ := H.allowed_square fr full hx hd
  have h₃ : Nonempty (RationalSquare V) → R.Commuting := by
    rintro ⟨Q⟩
    exact RootConstruction.commuting_of_test (Q.test (1 : Fin N → ℝ))
      Q.invariant Q.herm hV.ne' one_ne_zero two_ne_zero R
  exact ⟨⟨h₂,h₁ ∘ h₃⟩,⟨h₁,h₃ ∘ h₂⟩⟩

end Kpz.Yangian.SimpleRoots
