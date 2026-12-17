import Kpz.ThermalCurrent.VertexRootMonomials

/-!
# Covering a grade by orthogonal roots

A list of orthogonal long roots of grade one is enough to control
the whole grade if every remaining root is one positive Levi step
away from a root on the list. The direction of the step is reversed
for the dual representation. Each step acts on exactly one of the
distinguished roots, since two roots of grade one have nonnegative
scalar product.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


namespace Branching

open Kpz.ThermalRegister.Casimir

variable {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J L : Type} [Fintype L] [Fintype J] {R : RootBasis V L J}
    {ρ ω η : L → ℝ} {Γ : LongRoots I L} {a : I → J}
    {X : Matrix (Fin d) Unit ℂ} {Y : Matrix Unit (Fin d) ℂ}


variable {dual : Bool} {δ i j k : J}

def Shift (w : J → L → ℝ) (dual : Bool) (δ i j : J) : Prop :=
  if dual then w δ + w j = w i else w δ + w i = w j

structure Cover (w : J → L → ℝ) (ω : L → ℝ) (Γ : LongRoots I L) (dual : Bool) where
  index : I → J
  root : ∀ i, w (index i) = Γ.γ i
  grade : ∀ i, ω ⬝ᵥ w (index i) = 1
  step : ∀ j, ω ⬝ᵥ w j = 1 → ∃ i, j = index i ∨
    ∃ δ, ω ⬝ᵥ w δ = 0 ∧ Shift w dual δ (index i) j

def directionOp (R : RootBasis V L J) (dual : Bool) (δ : J) :=
  if dual then R.E δ else R.F δ

def coefficient (R : RootBasis V L J) (dual : Bool) (δ i j : J) : ℂ :=
  -((if dual then R.N δ j i else R.N δ i j : ℝ):ℂ)

lemma action (hδ : ω ⬝ᵥ R.rootWeight δ = 0) (hi : ω ⬝ᵥ R.rootWeight i = 1)
    (hc : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1) :
    adM (directionOp R dual δ) (R.F i) = ∑ j, coefficient R dual δ i j • R.F j := by
  cases dual with
  | false =>
    rw [directionOp,ite_eq_right (by decide),R.toRootBrackets.lower]
    simp only [coefficient,Bool.false_eq_true,ite_false,neg_smul,sum_neg_distrib]
  | true =>
    have he : i ≠ δ := by rintro rfl; linarith
    have hz (j : J) : R.N i j δ = 0 := by
      by_contra hn
      rw [RootBasis.weight_add hn,dotProduct_add,hi] at hδ
      rcases hc j with hj | hj <;> linarith
    rw [directionOp,ite_eq_left rfl,ad_skew,RootBrackets.F,R.mixed i δ he]
    simp only [coefficient,ite_true,hz,Complex.ofReal_zero,zero_smul,zero_add,neg_smul,
      sum_neg_distrib,RootBrackets.F]

lemma shift_of_coeff (h : coefficient R dual δ i j ≠ 0) :
    Shift R.rootWeight dual δ i j := by
  cases dual <;> simp only [coefficient,Shift,Bool.false_eq_true,ite_false,ite_true,ne_eq,
    neg_eq_zero,Complex.ofReal_eq_zero] at h ⊢ <;> exact (RootBasis.weight_add h).symm

omit [Fintype L] [Fintype J] in
lemma shift_diff {w : J → L → ℝ} (h : Shift w dual δ i j) :
    w j - w i = if dual then -w δ else w δ := by
  cases dual <;> simp only [Shift,Bool.false_eq_true,ite_false,ite_true] at h ⊢
  · rw [← h,add_sub_cancel_right]
  rw [← h,add_comm,sub_add_cancel_left]

lemma shift_grade (hδ : ω ⬝ᵥ R.rootWeight δ = 0) (hi : ω ⬝ᵥ R.rootWeight i = 1)
    (h : Shift R.rootWeight dual δ i j) : ω ⬝ᵥ R.rootWeight j = 1 := by
  have he := congrArg (fun u => ω ⬝ᵥ u) (shift_diff h)
  rw [dotProduct_sub,hi] at he
  split at he <;> simp [hδ] at he <;> linarith

lemma strict_dot {u v : L → ℝ} (hu : u ⬝ᵥ u ≤ 2) (hv : v ⬝ᵥ v = 2) (hne : u ≠ v) :
    u ⬝ᵥ v < 2 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hp : 0 < (u-v) ⬝ᵥ (u-v) := Finset.sum_pos' (fun j _ => mul_self_nonneg _)
    ⟨i,mem_univ _,mul_self_pos.mpr (sub_ne_zero.mpr hi)⟩
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm v u] at hp
  linarith

lemma additive (R : RootBasis V L J) (u : L → ℝ) : R.Weight (R.values u) := by
  intro i j k h
  change u ⬝ᵥ R.rootWeight k = u ⬝ᵥ R.rootWeight i + u ⬝ᵥ R.rootWeight j
  rw [RootBasis.weight_add h,dotProduct_add]

variable [Nonempty J]

lemma active (h : RootFrame R ρ) (he : Shift R.rootWeight dual δ i j)
    (hn : R.rootWeight i ⬝ᵥ R.rootWeight i = 2) : coefficient R dual δ i j ≠ 0 := by
  obtain ⟨u,hu⟩ := h.chamber
  have hh : 0 < R.rootWeight δ ⬝ᵥ R.rootWeight δ := by
    obtain ⟨b,hb⟩ := R.nonzero δ
    exact Finset.sum_pos' (fun a _ => mul_self_nonneg _) ⟨b,mem_univ _,mul_self_pos.mpr hb⟩
  cases dual <;> simp only [coefficient,Shift,Bool.false_eq_true,ite_false,ite_true,ne_eq,
    neg_eq_zero,Complex.ofReal_eq_zero] at he ⊢
  · have hz := h.short j
    rw [← he,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm (R.rootWeight i)
      (R.rootWeight δ)] at hz
    exact RootBasis.add_at h.positive h.distinct (h.faithful δ) (h.faithful i)
      (show R.rootWeight δ ⬝ᵥ R.rootWeight i < 0 by linarith) he.symm
  have hp : 0 < R.rootWeight δ ⬝ᵥ R.rootWeight i := by
    rw [← he,dotProduct_add]
    rw [← he,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm (R.rootWeight j)
      (R.rootWeight δ)] at hn
    linarith [h.short j]
  have hl : R.values u δ < R.values u i := by
    change u ⬝ᵥ R.rootWeight δ < u ⬝ᵥ R.rootWeight i
    rw [← he,dotProduct_add]
    exact lt_add_of_pos_right _ (hu j)
  obtain ⟨k,hk⟩ := RootBasis.sub_of_positive h.positive (h.faithful δ) (h.faithful i)
    hp (additive R u) (fun t => (hu t).le) hl
  have hkj := h.distinct (add_left_cancel ((RootBasis.weight_add hk).symm.trans he.symm))
  exact hkj ▸ hk

lemma nonnegative (h : RootFrame R ρ)
    (hc : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1)
    (hi : ω ⬝ᵥ R.rootWeight i = 1) (hj : ω ⬝ᵥ R.rootWeight j = 1) :
    0 ≤ R.rootWeight i ⬝ᵥ R.rootWeight j := by
  by_contra! hn
  obtain ⟨k,hk⟩ := RootBasis.add_of_negative h.positive (h.faithful i) (h.faithful j) hn
  have he := hc k
  rw [RootBasis.weight_add hk,dotProduct_add,hi,hj] at he
  norm_num at he

lemma other_zero (h : RootFrame R ρ)
    (hc : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1)
    (hδ : ω ⬝ᵥ R.rootWeight δ = 0) (hi : ω ⬝ᵥ R.rootWeight i = 1)
    (hk : ω ⬝ᵥ R.rootWeight k = 1) (he : Shift R.rootWeight dual δ i j)
    (hne : j ≠ i) (hn : R.rootWeight i ⬝ᵥ R.rootWeight i = 2)
    (ho : R.rootWeight k ⬝ᵥ R.rootWeight i = 0) :
    adM (directionOp R dual δ) (R.F k) = 0 := by
  rw [action hδ hk hc]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases hz : coefficient R dual δ k t = 0
  · rw [hz,zero_smul]
  have hf := shift_of_coeff hz
  have hx := (shift_diff he).trans (shift_diff hf).symm
  have hp := nonnegative h hc (shift_grade hδ hk hf) hi
  have hlt := strict_dot (h.short j) hn (h.distinct.ne hne)
  have hv := congrArg (fun u => u ⬝ᵥ R.rootWeight i) hx
  rw [sub_dotProduct,sub_dotProduct,ho,hn] at hv
  linarith

end Branching
end Kpz.ThermalCurrent
