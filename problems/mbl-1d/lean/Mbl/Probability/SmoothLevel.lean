module

public import Mbl.Probability.Diagonalization
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Regularity at a simple eigenvalue

A continuous labelled eigenvalue of a smooth matrix family is smooth at
any point where it is simple. Other levels may coincide there. The real
implicit function theorem applies because the derivative of the
characteristic determinant is the product of the other gaps.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Function
open scoped Topology ContDiff

namespace Mbl.Probability

open Memory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {n : ℕ∞ω}

private lemma invertible_real {L : ℝ →L[ℝ] ℝ} (h : L 1 ≠ 0) : L.IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
  · apply ContinuousLinearMap.ext_ring
    simp [h]
  · apply ContinuousLinearMap.ext_ring
    simp [h]

theorem implicit_real_level [CompleteSpace E] {F : E × ℝ → ℝ} {f : E → ℝ}
    (hF : ContDiffAt ℝ n F (x,f x)) (hn : n ≠ 0) (hf : ContinuousAt f x)
    (hz : ∀ y, F (y,f y) = 0) {d : ℝ}
    (hd : HasDerivAt (fun t => F (x,t)) d (f x)) (hne : d ≠ 0) :
    ContDiffAt ℝ n f x := by
  have hi : (fderiv ℝ F (x,f x) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    apply invertible_real
    have h₁ := (hasDerivAt_const (f x) x).prodMk (hasDerivAt_id' (f x))
    have h₂ : HasDerivAt (fun t => F (x,t)) (fderiv ℝ F (x,f x) (0,1)) (f x) :=
      (hF.differentiableAt hn).hasFDerivAt.comp_hasDerivAt (f x) h₁
    change fderiv ℝ F (x,f x) (0,1) ≠ 0
    rw [h₂.unique hd]
    exact hne
  refine (hF.contDiffAt_implicitFunction hn hi).congr_of_eventuallyEq ?_
  have ht : Tendsto (fun y => (y,f y)) (𝓝 x) (𝓝 (x,f x)) :=
    continuousAt_id.prodMk_nhds hf
  filter_upwards [ht.eventually (hF.eventually_apply_eq_iff_implicitFunction hn hi)] with y hy
  exact (hy.mp ((hz y).trans (hz x).symm)).symm

namespace HasLevels

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matrix with spectral parameter t. -/
def shift (H : Matrix ι ι ℂ) (t : ℝ) := (t : ℂ) • (1 : Matrix ι ι ℂ) - H

variable {H : Matrix ι ι ℂ} {e : ι → ℝ} {U : Matrix ι ι ℂ}

lemma coords_shift (hU : U ∈ unitary (Matrix ι ι ℂ)) (he : coords U H = realDiag e)
    (t : ℝ) : coords U (shift H t) = realDiag (fun i => t - e i) := by
  have h : coords U ((t : ℂ) • (1 : Matrix ι ι ℂ)) = (t : ℂ) • 1 := by
    rw [coords, Matrix.mul_smul, Matrix.smul_mul, ← coords, coords_one hU]
  rw [shift, coords_sub, h, he]
  ext i j
  by_cases hij : i = j <;> simp [realDiag, hij]

lemma shift_det (h : HasLevels H e) (t : ℝ) :
    (shift H t).det = ((∏ i, (t - e i) : ℝ) : ℂ) := by
  obtain ⟨U,hU,he⟩ := h
  have hd : (coords U (shift H t)).det = (shift H t).det := by
    rw [coords, det_mul_comm, ← Matrix.mul_assoc, (Unitary.mem_iff.mp hU).2, Matrix.one_mul]
  rw [← hd, coords_shift hU he, realDiag, det_diagonal, Complex.ofReal_prod]

lemma shift_zero (h : HasLevels H e) (a : ι) : (shift H (e a)).det = 0 := by
  rw [h.shift_det, prod_eq_zero (mem_univ a) (sub_self _), Complex.ofReal_zero]

lemma shift_adjugate_ne (h : HasLevels H e) (a : ι) (hs : ∀ b, b ≠ a → e b ≠ e a) :
    (shift H (e a)).adjugate ≠ 0 := by
  obtain ⟨U,hU,he⟩ := h
  intro hz
  have h₁ := congrArg Matrix.adjugate (coords_shift hU he (e a))
  rw [coords, adjugate_mul_distrib, adjugate_mul_distrib, hz, Matrix.zero_mul, Matrix.mul_zero,
    realDiag, adjugate_diagonal] at h₁
  have h₂ := congrArg (fun M : Matrix ι ι ℂ => M a a) h₁
  simp only [Matrix.zero_apply, diagonal_apply_eq] at h₂
  exact (prod_ne_zero_iff.mpr (fun b hb => Complex.ofReal_ne_zero.mpr
    (sub_ne_zero.mpr (hs b (mem_erase.mp hb).1).symm))) h₂.symm

lemma shift_derivative (h : HasLevels H e) (a : ι) :
    HasDerivAt (fun t => (shift H t).det.re)
      (∏ b ∈ univ.erase a, (e a - e b)) (e a) := by
  let g := fun t : ℝ => ∏ b ∈ univ.erase a, (t - e b)
  have hg : DifferentiableAt ℝ g (e a) := by unfold g; fun_prop
  have he : (fun t => (shift H t).det.re) = fun t => g t * (t - e a) := by
    funext t
    rw [h.shift_det, Complex.ofReal_re]
    exact (prod_erase_mul _ _ (mem_univ a)).symm
  rw [he]
  simpa [g] using hg.hasDerivAt.fun_mul ((hasDerivAt_id' (e a)).sub_const (e a))

lemma contDiffAt_det {A : E → Matrix ι ι ℂ}
    (ha : ∀ i j, ContDiffAt ℝ n (fun y => A y i j) x) :
    ContDiffAt ℝ n (fun y => (A y).det) x := by
  simp only [Matrix.det_apply']
  fun_prop

omit [Fintype ι] in
lemma contDiffAt_shift {A : E → Matrix ι ι ℂ} {t : E → ℝ}
    (ha : ∀ i j, ContDiffAt ℝ n (fun y => A y i j) x)
    (ht : ContDiffAt ℝ n t x) (i j : ι) :
    ContDiffAt ℝ n (fun y => shift (A y) (t y) i j) x := by
  have hc : ContDiffAt ℝ n (fun y => (t y : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x ht
  simp only [shift, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem contDiffAt_level [CompleteSpace E] {A : E → Matrix ι ι ℂ} {f : E → ι → ℝ}
    (h : ∀ y, HasLevels (A y) (f y))
    (ha : ∀ i j, ContDiffAt ℝ n (fun y => A y i j) x) (hn : n ≠ 0)
    (a : ι) (hf : ContinuousAt (fun y => f y a) x)
    (hs : ∀ b, b ≠ a → f x b ≠ f x a) :
    ContDiffAt ℝ n (fun y => f y a) x := by
  let F : E × ℝ → ℝ := fun p => (shift (A p.1) p.2).det.re
  have hF : ContDiffAt ℝ n F (x,f x a) := by
    have ha' (i j) : ContDiffAt ℝ n (fun p : E × ℝ => A p.1 i j) (x,f x a) :=
      (ha i j).comp (x,f x a) contDiffAt_fst
    have ht : ContDiffAt ℝ n (fun p : E × ℝ => (shift (A p.1) p.2).det) (x,f x a) :=
      contDiffAt_det (A := fun p : E × ℝ => shift (A p.1) p.2)
        (contDiffAt_shift (A := fun p : E × ℝ => A p.1) ha' contDiffAt_snd)
    exact Complex.reCLM.contDiff.contDiffAt.comp (x,f x a) ht
  refine implicit_real_level hF hn hf ?_ ((h x).shift_derivative a) ?_
  · intro y
    simp [F, (h y).shift_zero]
  · exact prod_ne_zero_iff.mpr fun b hb => sub_ne_zero.mpr (hs b (mem_erase.mp hb).1).symm

end HasLevels

end Mbl.Probability
