import Kpz.Profile.ScatterHighestSpace

/-!
# Highest weights under a scalar quadratic identity

Evaluating the diagonal of the quadratic identity on a highest
vector gives a quadratic equation for each component of its
weight. Earlier components enter only through their partial sum.
-/

noncomputable section

open Matrix Finset

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)} {v : ι → ℂ} {w : Fin d → ℂ}

def WeightEquation (w : Fin d → ℂ) (r : ℂ) : Prop :=
  ∀ i : Fin d, (w i)^2 + (∑ j ∈ Iio i, w j) - i.val * w i = r^2

lemma Extremal.square_diagonal (h : Extremal X v w) (hx : Brackets X X)
    (i j : Fin d) :
    (X i j * X j i) *ᵥ v =
      (if j = i then (w i)^2 • v else 0) +
      (if j < i then (w j - w i) • v else 0) := by
  rcases lt_trichotomy j i with hj | hj | hj
  · have he := hx i j j i
    rw [ite_eq_left rfl, ite_eq_left rfl] at he
    rw [ite_eq_right hj.ne, ite_eq_left hj, zero_add, sub_eq_iff_eq_add.mp he,
      add_mulVec, sub_mulVec, h.diag, h.diag, ← mulVec_mulVec, h.kill i j hj,
      mulVec_zero, add_zero, sub_smul]
  · subst j
    simp [← mulVec_mulVec, h.diag, mulVec_smul, smul_smul, sq]
  rw [← mulVec_mulVec, h.kill _ _ hj, mulVec_zero, ite_eq_right hj.ne',
    ite_eq_right hj.not_gt, zero_add]

lemma Extremal.weight_equation (h : Extremal X v w) (hx : Brackets X X)
    (hv : v ≠ 0) {r : ℂ} (hq : X * X = (r^2) • 1) : WeightEquation w r := by
  intro i
  have he := congrArg (fun M : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ) => M i i *ᵥ v) hq
  rw [Matrix.mul_apply, sum_mulVec, Matrix.smul_apply, Matrix.one_apply_eq, smul_mulVec,
    one_mulVec] at he
  simp_rw [h.square_diagonal hx] at he
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ i), ← sum_filter,
    show Finset.univ.filter (fun j => j < i) = Finset.Iio i by ext; simp,
    ← Finset.sum_smul, Finset.sum_sub_distrib, sum_const, nsmul_eq_mul, Fin.card_Iio,
    ← add_smul, ← add_sub_assoc] at he
  exact (smul_left_injective ℂ hv) he

namespace WeightEquation

variable {r : ℂ} (h : WeightEquation w r)

include h in
lemma first [NeZero d] : w 0 = r ∨ w 0 = -r := by
  have he := h 0
  rw [show Iio (0 : Fin d) = ∅ by ext; simp, sum_empty, Fin.val_zero,
    Nat.cast_zero, zero_mul, sub_zero, add_zero] at he
  exact sq_eq_sq_iff_eq_or_eq_neg.mp he

include h in
lemma upper [NeZero d] (hr : 0 ≤ r.re)
    (hd : ∀ i j, i < j → (w j).re ≤ (w i).re) (j : Fin d) :
    (w j).re ≤ r.re := by
  have hm : (w 0).re ≤ r.re := by
    rcases h.first with he | he
    · rw [he]
    rw [he, Complex.neg_re]
    linarith
  rcases (Fin.zero_le j).eq_or_lt with hh | hh
  · rwa [← hh]
  exact (hd _ _ hh).trans hm

lemma prefix_sum {p i : Fin d} (hp : p ≤ i)
    (hc : ∀ j < i, w j = if j < p then r else p.val - r) :
    (∑ j ∈ Iio i, w j) = i.val * ((p.val:ℂ)-r) + p.val * (2*r - p.val) := by
  have he : (Iio i).filter (fun j => j < p) = Iio p := by
    ext j
    simp only [mem_filter, mem_Iio, and_iff_right_iff_imp]
    exact fun h => h.trans_le hp
  calc
    _ = ∑ j ∈ Iio i, ((p.val:ℂ)-r + if j < p then 2*r - p.val else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hc j (mem_Iio.mp hj)]
      split_ifs <;> ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, he, sum_const, sum_const, Fin.card_Iio, Fin.card_Iio,
        nsmul_eq_mul, nsmul_eq_mul]

include h in
lemma next {p i : Fin d} (hp : p ≤ i)
    (hc : ∀ j < i, w j = if j < p then r else p.val - r) :
    w i = (p.val:ℂ) - r ∨ w i = (i.val:ℂ) - p.val + r := by
  have he := h i
  rw [prefix_sum hp hc] at he
  apply or_iff_not_imp_left.mpr
  intro hn
  have : (w i - ((p.val:ℂ)-r)) * (w i - ((i.val:ℂ) - p.val + r)) = 0 := by
    linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hn))

end WeightEquation

end Kpz.Profile.Scatter
