import Gacs.CorrelationBound
import Gacs.Information

/-!
# Mutual information is at most the logarithm of the operator Schmidt rank

The input is a bipartite state `A A†` in eigenbases of its marginals.
Columns of `A` are orthogonal and include the square roots of the
nonzero eigenvalues. The three spectral identities are given as Gram
matrices. We use the ordinary entropy of the corresponding spectra.
-/

noncomputable section
namespace Gacs.Correlation
open Finset Matrix Real
open Gacs.Erasure (entropy)
open scoped ComplexConjugate

variable {I J E : Type*} [Fintype I] [Fintype J] [Fintype E]
  [DecidableEq I] [DecidableEq J] [DecidableEq E]

omit [Fintype I] [DecidableEq J] in
theorem HasWeights.diag {f : I → J → ℂ} {a : I → ℝ} (h : HasWeights f a) (i : I) :
    ∑ j, ‖f i j‖^2 = a i := by
  have hh := h i i
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simpa only [ite_true,Complex.mul_conj,Complex.sq_norm] using hh

def component (A : Matrix (I × J) E ℂ) (e : E) (z : I × J) := A z e

structure Spectra (A : Matrix (I × J) E ℂ) (p : E → ℝ) (a : I → ℝ) (b : J → ℝ) : Prop where
  left : HasWeights (rows A) a
  right : HasWeights (cols A) b
  joint : HasWeights (component A) p
  normalized : ∑ e, p e = 1
  pp : ∀ e, 0 < p e
  pa : ∀ i, 0 < a i
  pb : ∀ j, 0 < b j

variable {A : Matrix (I × J) E ℂ} {p : E → ℝ} {a : I → ℝ} {b : J → ℝ}

theorem Spectra.marginals (h : Spectra A p a b) (f : I → ℝ) (g : J → ℝ) :
    ∑ e, ∑ z, weight A e z * (f z.1 + g z.2) =
      (∑ i, a i * f i) + ∑ j, b j * g j := by
  simp only [Fintype.sum_prod_type,mul_add,sum_add_distrib]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp only [← sum_mul]
    have he := h.left.diag i
    rw [Fintype.sum_prod_type] at he
    exact congrArg (fun s => s*f i) he
  · rw [sum_comm]
    simp_rw [sum_comm (s := univ) (t := univ) (f := fun e j => weight A e (_,j) * g j)]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [← sum_mul]
    have he := h.right.diag j
    simp only [cols,Fintype.sum_prod_type,Complex.norm_conj] at he
    exact congrArg (fun s => s*g j) he

theorem Spectra.scale_pos (h : Spectra A p a b) (z : I × J) :
    0 < densityScale a b z := by
  unfold densityScale invRoot
  exact mul_pos (inv_pos.mpr (sqrt_pos.mpr (h.pa _))) (inv_pos.mpr (sqrt_pos.mpr (h.pb _)))

theorem Spectra.scale_log (h : Spectra A p a b) :
    2 * (∑ e, ∑ z, weight A e z * log (densityScale a b z)) = entropy a + entropy b := by
  have he (z : I × J) :
      2 * log (densityScale a b z) = -log (a z.1) + -log (b z.2) := by
    have ha := sqrt_pos.mpr (h.pa z.1)
    have hb := sqrt_pos.mpr (h.pb z.2)
    rw [densityScale, invRoot, invRoot, log_mul (by positivity) (by positivity),
      log_inv,log_inv,log_sqrt (h.pa _).le,log_sqrt (h.pb _).le]
    ring
  unfold entropy
  rw [← h.marginals (fun i => -log (a i)) (fun j => -log (b j))]
  simp only [mul_sum]
  exact sum_congr rfl fun e _ => sum_congr rfl fun z _ => by rw [mul_left_comm,he]

theorem information_rank (h : Spectra A p a b) :
    entropy a + entropy b - entropy p ≤ log (regroup (A*Aᴴ)).rank := by
  have he (e : E) : ∑ z, weight A e z = p e := h.joint.diag e
  have hw (e : E) (z : I × J) : 0 ≤ weight A e z := sq_nonneg _
  have hh := overlap_log hw h.scale_pos h.pp he h.normalized
  have ht : 0 < ∑ e, overlap (weight A) (densityScale a b) e ^ 2 := by
    have hn : Nonempty E := by
      by_contra! hi
      have hz := h.normalized
      simp at hz
    exact sum_pos (fun e _ => pow_pos (overlap_pos hw h.scale_pos h.pp he e) 2)
      univ_nonempty
  have hs : ∑ e, p e * log (p e) = -entropy p := by simp [entropy]
  rw [hs,h.scale_log] at hh
  refine le_trans ?_ (hh.trans (log_le_log ht (diagonal_le_rank A h.left h.right h.pa h.pb)))
  linarith

end Gacs.Correlation
