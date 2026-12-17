import Kpz.Yangian.TraceProjection

/-!
# Spin words span the matrix algebra

The trace projection onto their span commutes with left multiplication
by every spin. Each block sending one input column to one output column
is therefore scalar by Schur's lemma, so the projection is right
multiplication by a fixed matrix. It fixes the identity and is hence
itself the identity. This is the finite-dimensional self-adjoint
version of Burnside's theorem.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} (V : Rep G (Fin d))

def spinWord : List (Fin N) → One d
  | [] => 1
  | a :: w => V.T a * spinWord w

@[simp] lemma spinWord_nil : spinWord V [] = 1 := rfl

@[simp] lemma spinWord_cons (a : Fin N) (w : List (Fin N)) :
    spinWord V (a :: w) = V.T a * spinWord V w := rfl

@[simp] lemma spinWord_single (a : Fin N) : spinWord V [a] = V.T a := by
  rw [spinWord_cons, spinWord_nil, mul_one]

lemma spinWord_append (v w : List (Fin N)) :
    spinWord V (v ++ w) = spinWord V v * spinWord V w := by
  induction v with
  | nil => simp
  | cons a v ih => simp only [List.cons_append, spinWord_cons, ih, mul_assoc]

lemma spinWord_adjoint (w : List (Fin N)) : (spinWord V w)ᴴ = spinWord V w.reverse := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [spinWord_cons, conjTranspose_mul, ih, V.herm, List.reverse_cons,
      spinWord_append, spinWord_single]

def wordSpan : Submodule ℂ (One d) := Submodule.span ℂ (Set.range (spinWord V))

lemma word_mem (w : List (Fin N)) : spinWord V w ∈ wordSpan V :=
  Submodule.subset_span ⟨w,rfl⟩

lemma word_left (a : Fin N) (M : One d) (hm : M ∈ wordSpan V) : V.T a * M ∈ wordSpan V := by
  unfold wordSpan at hm
  induction hm using Submodule.span_induction with
  | mem M h =>
    obtain ⟨w,rfl⟩ := h
    exact word_mem V (a::w)
  | zero => rw [mul_zero]; exact (wordSpan V).zero_mem
  | add _ _ _ _ hx hy => rw [mul_add]; exact (wordSpan V).add_mem hx hy
  | smul c _ _ hx => rw [mul_smul_comm]; exact (wordSpan V).smul_mem c hx

lemma word_right (a : Fin N) (M : One d) (hm : M ∈ wordSpan V) : M * V.T a ∈ wordSpan V := by
  unfold wordSpan at hm
  induction hm using Submodule.span_induction with
  | mem M h =>
    obtain ⟨w,rfl⟩ := h
    rw [← spinWord_single V a, ← spinWord_append]
    exact word_mem V _
  | zero => rw [zero_mul]; exact (wordSpan V).zero_mem
  | add _ _ _ _ hx hy => rw [add_mul]; exact (wordSpan V).add_mem hx hy
  | smul c _ _ hx => rw [smul_mul_assoc]; exact (wordSpan V).smul_mem c hx

lemma word_star : SelfAdjointSpace (wordSpan V) := by
  intro M hm
  unfold wordSpan at hm
  induction hm using Submodule.span_induction with
  | mem M h =>
    obtain ⟨w,rfl⟩ := h
    rw [spinWord_adjoint]
    exact word_mem V _
  | zero => rw [conjTranspose_zero]; exact (wordSpan V).zero_mem
  | add _ _ _ _ hx hy => rw [conjTranspose_add]; exact (wordSpan V).add_mem hx hy
  | smul c _ _ hx => rw [conjTranspose_smul]; exact (wordSpan V).smul_mem _ hx

section Blocks

variable (P : Module.End ℂ (One d))

private def columnBlock (j l : Fin d) : One d :=
  Matrix.of fun i k => P (Matrix.single k l 1) i j

private lemma entry_blocks (M : One d) (i j : Fin d) :
    P M i j = ∑ l, ∑ k, M k l * columnBlock P j l i k := by
  have hm : M = ∑ k, ∑ l, M k l • Matrix.single k l 1 := by
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
    exact Matrix.matrix_eq_sum_single M
  conv_lhs => rw [hm]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    columnBlock, Matrix.of_apply]
  rw [Finset.sum_comm]

/-- Commutation with left spin multiplication determines a map from
its value at the identity. -/
theorem right_multiplier (hp : ∀ a M, P (V.T a * M) = V.T a * P M) :
    ∃ C : One d, ∀ M, P M = M * C := by
  have hh (l j : Fin d) : ∃ c : ℂ, columnBlock P j l = c • 1 := by
    apply V.irred
    intro a
    ext i k
    have he := congrFun (congrFun (hp a (Matrix.single k l 1)) i) j
    rw [entry_blocks] at he
    simp only [Matrix.mul_apply, Matrix.single_apply, ite_and, mul_ite, ite_mul, zero_mul, mul_zero, mul_one,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      at he
    simpa only [Matrix.mul_apply, columnBlock, of_apply, mul_comm] using he
  choose c hc using hh
  refine ⟨Matrix.of c, fun M => ?_⟩
  ext i j
  rw [entry_blocks, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [hc, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, of_apply]

end Blocks

theorem wordSpan_top : wordSpan V = ⊤ := by
  obtain ⟨P,hP⟩ := (word_star V).projection
  obtain ⟨C,hC⟩ := right_multiplier V P (fun a =>
    hP.left (word_star V) (word_left V a) (word_right V a))
  have h₁ := hC 1
  rw [hP.fix (word_star V) (show (1 : One d) ∈ wordSpan V from word_mem V []), one_mul] at h₁
  apply top_unique
  intro M _
  simpa only [hC, ← h₁, mul_one] using hP.mem M

theorem spinWords_ext {f : Module.Dual ℂ (One d)} (he : ∀ w, f (spinWord V w) = 0)
    (M : One d) : f M = 0 := by
  have hm : M ∈ wordSpan V := by rw [wordSpan_top]; exact Submodule.mem_top
  unfold wordSpan at hm
  induction hm using Submodule.span_induction with
  | mem x hx => obtain ⟨w,rfl⟩ := hx; exact he w
  | zero => rw [map_zero]
  | add _ _ _ _ hx hy => rw [map_add, hx, hy, zero_add]
  | smul _ _ _ hx => rw [map_smul, hx, smul_zero]

end Kpz.Yangian
