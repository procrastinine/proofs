module

public import Mbl.LateTime.Dephasing
public import Mbl.Probability.Packet

/-!
# Finite-time dephasing for matrix elements

If a wave is a sum of separated frequencies and the sum of the
squared lengths of its components is at most one, then the average
of a bounded observable is close to the diagonal contribution.
No orthogonality of the components is assumed.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Mbl.LateTime

open Probability Probability.Packet

lemma phase_difference (a b t : ℝ) : star (phase b t) * phase a t = phase (a-b) t := by
  simp only [phase, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_add]
  congr 1
  push_cast
  ring

variable {ι α : Type*} [Fintype ι] [Fintype α] {e : α → ℝ} {v : α → ι → ℂ}
    {y : ℝ → ι → ℂ} {δ T : ℝ}

lemma wave_pairs (hy : ∀ t, y t = ∑ a, phase (e a) t • v a)
    (B : Matrix ι ι ℂ) (t : ℝ) :
    elem (y t) B (y t) =
      ∑ a, ∑ b, phase (e a - e b) t * elem (v b) B (v a) := by
  rw [hy t, elem, star_sum, mulVec_sum, dotProduct_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_dotProduct]
  refine sum_congr rfl fun b _ => ?_
  rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, phase_difference, elem]

theorem vector_dephasing [DecidableEq ι] {B : Matrix ι ι ℂ}
    (hδ : 0 < δ) (hT : 0 < T) (he : ∀ a b, a ≠ b → δ ≤ |e a - e b|)
    (hy : ∀ t, y t = ∑ a, phase (e a) t • v a)
    (hn : ∀ t, size (y t) ≤ 1) (hv : ∑ a, size (v a)^2 ≤ 1) (hb : ‖B‖ ≤ 1) :
    ‖mean (fun t => elem (y t) B (y t)) T - ∑ a, elem (v a) B (v a)‖ ≤
      18 / (T*δ) := by
  classical
  have hinj : Function.Injective e := by
    intro a b hh
    by_contra hne
    exact hδ.not_ge (by simpa only [hh, sub_self, abs_zero] using he a b hne)
  have hm (a) : (univ.filter (fun b => e b = e a)).card ≤ 1 := by
    exact card_le_one.mpr fun b hb c hc =>
      hinj ((mem_filter.mp hb).2.trans (mem_filter.mp hc).2.symm)
  have hc (a b) (_ : e a ≠ e b) : ‖elem (v b) B (v a)‖ ≤ (size (v a)^2 + size (v b)^2)/2 := by
    apply (elem_bound _ _ _).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
      (size_nonneg _) hb) (size_nonneg _)).trans
    nlinarith [sq_nonneg (size (v a) - size (v b))]
  have hw (t) : ‖elem (y t) B (y t)‖ ≤ 1 := by
    apply (elem_bound _ _ _).trans
    have hu := hn t
    have hz := (mul_le_of_le_one_left (size_nonneg (y t)) hb).trans hu
    exact (mul_le_of_le_one_left (size_nonneg _) hz).trans hu
  have hh := dephasing hδ hT (fun a b h => he a b (fun w => h (congrArg _ w)))
    hm (fun a => sq_nonneg (size (v a))) hv hc (wave_pairs hy B) hw
  norm_num [hinj.eq_iff] at hh
  exact hh

end Mbl.LateTime
