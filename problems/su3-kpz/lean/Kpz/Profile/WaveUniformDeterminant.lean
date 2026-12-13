module

public import Kpz.Profile.WaveUniformEigen
public import Kpz.Profile.WaveUniformExterior
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Differentiating a determinant at the identity

In the permutation expansion, every term except the diagonal one
has two vanishing factors. Hence only the trace contributes to the
first derivative.
-/

@[expose] public section

noncomputable section

open Matrix Set Filter
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {n : ℕ} {W : ℂ → SquareMatrix n} {A : SquareMatrix n} {S : Set ℂ}

private lemma smooth_prod {f : Fin n → ℂ → ℂ}
    (h : ∀ i, ContDiffOn ℂ 1 (f i) S) (s : Finset (Fin n)) :
    ContDiffOn ℂ 1 (fun x => ∏ i ∈ s, f i x) S := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using
      (contDiffOn_const : ContDiffOn ℂ 1 (fun _ : ℂ => (1:ℂ)) S)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a).mul ih

lemma smooth_det (h : ∀ i j, ContDiffOn ℂ 1 (fun z => W z i j) S) :
    ContDiffOn ℂ 1 (fun z => (W z).det) S := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ =>
    contDiffOn_const.mul (smooth_prod (f := fun i z => W z (σ i) i) (fun i => h _ _) _)

private lemma two_moved (σ : Equiv.Perm (Fin n)) (hs : σ ≠ 1) (i : Fin n) :
    ∃ j, j ≠ i ∧ σ j ≠ j := by
  by_contra! h
  apply hs
  apply Equiv.ext
  intro j
  change σ j = j
  by_cases hj : j = i
  · subst j
    by_contra hi
    exact hi (σ.injective (h (σ i) hi))
  exact h j hj

lemma deriv_det (h : ∀ i j, HasDerivAt (fun z => W z i j) (A i j) 0) (hw : W 0 = 1) :
    HasDerivAt (fun z => (W z).det) (trace A) 0 := by
  have hh (σ : Equiv.Perm (Fin n)) := (HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i z => W z (σ i) i) (f' := fun i => A (σ i) i)
    (fun i _ => h _ _)).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have ht := HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => hh σ)
  simp only [← Matrix.det_apply',hw] at ht
  convert ht using 1
  rw [Finset.sum_eq_single_of_mem (1 : Equiv.Perm (Fin n)) (Finset.mem_univ _) ?_]
  · simp [Matrix.trace,Matrix.diag,Matrix.one_apply]
  intro σ _ hσ
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨j,hj,hj'⟩ := two_moved σ hσ i
  rw [Finset.prod_eq_zero (f := fun j => (1 : SquareMatrix n) (σ j) j) (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
    (show (1 : SquareMatrix n) (σ j) j = 0 by simp [hj']),zero_smul]

lemma deriv_det_trace (h : ∀ i j, HasDerivAt (fun z => W z i j) (A i j) 0)
    (hw : W 0 = 1) (hd : ∀ z ∈ Arc.lower, (W z).det = 1) : trace A = 0 := by
  have ht : HasDerivAt (fun z : ℝ => (W z).det) (trace A) 0 := by
    apply HasDerivAt.comp_ofReal (e := fun z => (W z).det)
    rw [Complex.ofReal_zero]
    exact deriv_det h hw
  have hc : (fun z : ℝ => (W z).det) =ᶠ[𝓝 (0:ℝ)] (fun _ => (1:ℂ)) := by
    filter_upwards [Icc_mem_nhds (show (-1:ℝ) < 0 by norm_num) zero_lt_one] with t ht
    exact hd _ (Arc.lower_diameter (abs_le.mpr ht))
  exact (ht.congr_of_eventuallyEq hc.symm).unique (hasDerivAt_const _ _)

end Kpz.Profile.UniformColour.Certificate.Angular
