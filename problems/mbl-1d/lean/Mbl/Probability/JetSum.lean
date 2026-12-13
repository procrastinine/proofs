module

public import Mbl.Probability.JetTensor
public import Mbl.Probability.JetResampling

/-!
# Concentration for weighted sums of energy levels

The same random fields can enter every Hamiltonian, with different
directions in each one. Tensoring the differentiated eigenpairs makes
any weighted sum a single level. This gives one estimate simultaneously
for all choices of a state in each system.
-/

@[expose] public section
noncomputable section

open Finset Matrix MeasureTheory Function
open scoped ENNReal Kronecker

namespace Mbl.Probability

open Jet

universe u

variable {I α τ : Type*} [DecidableEq α] [DecidableEq I]
    {J : τ → Type u} [∀ a, Fintype (J a)]
    {H : ∀ a, (I → ℝ) → Matrix (J a) (J a) ℂ}
    {C : ∀ a, α → Matrix (J a) (J a) ℂ}

lemma Tensor.total_continuous {X ι κ : Type*} [TopologicalSpace X]
    [DecidableEq ι] [DecidableEq κ] {A : X → Matrix ι ι ℂ} {B : X → Matrix κ κ ℂ}
    (ha : Continuous A) (hb : Continuous B) : Continuous (fun x => Tensor.total (A x) (B x)) := by
  refine continuous_matrix fun ⟨i,j⟩ ⟨k,l⟩ => ?_
  simp only [Tensor.total, Matrix.add_apply, kronecker_apply]
  fun_prop

lemma Jet.realize_sum (hH : ∀ a, Continuous (H a)) (h : ∀ a x, (H a x).IsHermitian)
    (hC : ∀ a j, (C a j).IsHermitian) (d : α → I) (S : Finset α)
    (hl : ∀ a j, j ∈ S → ∀ x t,
      H a (update x (d j) t) = H a x + ((t - x (d j) : ℝ) : ℂ) • C a j)
    (b : τ → ℝ) {U : Finset τ} (hU : U.Nonempty) :
    ∃ (ι : Type u) (_ : Fintype ι) (G : (I → ℝ) → Matrix ι ι ℂ) (D : α → Matrix ι ι ℂ),
      Fintype.card ι = ∏ a ∈ U, Fintype.card (J a) ∧
      Continuous G ∧ (∀ x, (G x).IsHermitian) ∧ (∀ j, (D j).IsHermitian) ∧
      (∀ j ∈ S, ∀ x t, G (update x (d j) t) = G x + ((t - x (d j) : ℝ) : ℂ) • D j) ∧
      ∀ x (p : ∀ a, JetState (affine (H a x) (C a))), ∃ q : JetState (affine (G x) D),
        ∀ T, q.energy T = ∑ a ∈ U, b a * (p a).energy T := by
  classical
  have h₁ (a) : Continuous (fun x => (b a : ℂ) • H a x) := (continuous_const (y := (b a : ℂ))).smul (hH a)
  have h₂ (a x) : ((b a : ℂ) • H a x).IsHermitian :=
    (h a x).smul (by simp [IsSelfAdjoint])
  have h₃ (a j) : ((b a : ℂ) • C a j).IsHermitian :=
    (hC a j).smul (by simp [IsSelfAdjoint])
  have h₄ (a j) (hj : j ∈ S) (x t) :
      (b a : ℂ) • H a (update x (d j) t) =
        (b a : ℂ) • H a x + ((t - x (d j) : ℝ) : ℂ) • (b a : ℂ) • C a j := by
    rw [hl a j hj, smul_add, smul_comm]
  induction hU using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine ⟨J a, inferInstance, _, _, by simp, h₁ a, h₂ a, h₃ a, h₄ a, ?_⟩
    intro x p
    exact ⟨(p a).affine_weighted (b a), fun T => (sum_singleton _ _).symm⟩
  | cons a U ha _ ih =>
    obtain ⟨ι, iι, G, D, hc, hg, hg', hd, hL, hp⟩ := ih
    let X := fun x => Tensor.total ((b a : ℂ) • H a x) (G x)
    let Y := fun j => Tensor.total ((b a : ℂ) • C a j) (D j)
    refine ⟨J a × ι, inferInstance, X, Y, ?_, Tensor.total_continuous (h₁ a) hg,
      fun x => Tensor.total_hermitian (h₂ a x) (hg' x),
      fun j => Tensor.total_hermitian (h₃ a j) (hd j), ?_, ?_⟩
    · rw [prod_cons, Fintype.card_prod, hc]
    · intro j hj x t
      dsimp only [X,Y]
      rw [h₄ a j hj, hL j hj, Tensor.total_line]
    · intro x p
      obtain ⟨q,hq⟩ := hp x p
      refine ⟨((p a).affine_weighted (b a)).affine_tensor q, fun T => ?_⟩
      rw [sum_cons, ← hq]
      rfl

variable [Fintype τ] [Fintype I] [Fintype α] {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]
    {q : ℝ → ℝ≥0∞}

/-- Simultaneous over every state in every factor, with no independence
between systems and no condition on the relative spacings of levels. -/
theorem jet_sum_detected_measure (hH : ∀ a, Continuous (H a)) (h : ∀ a x, (H a x).IsHermitian)
    (hC : ∀ a j, (C a j).IsHermitian) (d : α → I) (S : Finset α) (hS : S.Nonempty)
    (hμ : ∀ j ∈ S, ConditionalBound μ (d j) q)
    (hl : ∀ a j, j ∈ S → ∀ x t,
      H a (update x (d j) t) = H a x + ((t - x (d j) : ℝ) : ℂ) • C a j)
    (b : τ → ℝ) (c : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    μ {x | ∃ p : ∀ a, JetState (affine (H a x) (C a)),
      |(∑ a, b a * (p a).energy ∅) - c| ≤ δ ∧ η ≤ |∑ a, b a * (p a).energy S|} ≤
      2 * totalCost (∏ a, Fintype.card (J a)) S.card * q (8 * (δ / η) ^ (S.card : ℝ)⁻¹) := by
  cases isEmpty_or_nonempty τ with
  | inl hτ => simp [not_le.mpr hη]
  | inr hτ =>
    obtain ⟨ι, iι, G, D, hc, hg, hg', hd, hL, hp⟩ :=
      realize_sum hH h hC d S hl b univ_nonempty
    rw [← hc]
    refine (measure_mono ?_).trans (jet_detected_measure hg hg' hd d S hμ hL c hδ hη)
    rintro x ⟨p,he,hr⟩
    obtain ⟨z,hz⟩ := hp x p
    exact ⟨hS,z,by rwa [hz],by rwa [hz]⟩

end Mbl.Probability
