import Kpz.YangianCorrected.ExchangeRatio

/-!
# Exchange of two spins by total-spin resolution

An auxiliary spin component changes the total spin by at most one.
The previous recurrence therefore proves the full pencil identity.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Fundamental.Braid

open Finset PowerSeries Jet Doublet
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] {d : ℝ} {t : ℕ}


variable {q p : Triple A} {P : Fin (t+1) → A}

omit [NormedAlgebra ℂ A] in
lemma Resolution.eq_of_blocks (h : Resolution P) {U V : PowerSeries A}
    (he : ∀ i j, C (P i) * U * C (P j) = C (P i) * V * C (P j)) : U = V := by
  have f (Z : PowerSeries A) :
      ∑ i, ∑ j, C (P i) * Z * C (P j) = Z := by
    simp only [← Finset.mul_sum,← Finset.sum_mul,← map_sum,h.complete,map_one,mul_one,one_mul]
  rw [← f U,← f V]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => he _ _

structure Ladder (q p : Triple A) (d : ℝ) (P : Fin (t+1) → A)
    : Prop extends Resolution P where
  comm : ∀ i a, Commute ((q+p) a) (P i)
  block : ∀ i j a, P i * twist q p a * P j =
    ((totalCas d j:ℂ) - (totalCas d i:ℂ)) • (P i * q a * P j)
  selection : ∀ i j a, i.val ≠ j.val → i.val+1 ≠ j.val → j.val+1 ≠ i.val →
    P i * q a * P j = 0

namespace Ladder
variable (h : Ladder q p d P)
include h

lemma equation (hd : 0 < d) (a : Axis) :
    pencil (((2:ℂ)*Complex.I*d) • q a) (twist q p a) * exchangeSeries P d 1 =
    exchangeSeries P d 1 * pencil (((2:ℂ)*Complex.I*d) • q a) (-twist q p a) := by
  apply h.toResolution.eq_of_blocks
  intro i j
  rw [← mul_assoc (C (P i)),mul_assoc (_ * _),h.right,← mul_assoc (C (P i)),h.left,
    show times (eigenvalue d 1 j) (P j) =
      C (P j) * times (eigenvalue d 1 j) 1 by
        rw [← times_one,times_product,one_mul,mul_one],
    show times (eigenvalue d 1 i) (P i) =
      times (eigenvalue d 1 i) 1 * C (P i) by
        rw [← times_one,times_product,mul_one,one_mul],
    ← mul_assoc (_ * _),mul_assoc (times _ 1),mul_assoc (times _ 1),
    pencil_sandwich,pencil_sandwich,mul_smul_comm,smul_mul_assoc,mul_neg,neg_mul,
    h.block,← neg_smul,← pencil_times,← pencil_times,times_product,times_product,
    mul_one,one_mul,mul_comm (eigenvalue _ _ _)]
  by_cases he : i.val = j.val ∨ i.val+1 = j.val ∨ j.val+1 = i.val
  · rw [equations hd _ _ he]
  · simp only [not_or] at he
    rw [h.selection i j a he.1 he.2.1 he.2.2,times_zero,times_zero]

theorem sends (hd : 0 < d) {u v : ℂ} (hu : u-v = (2:ℂ)*Complex.I*d) :
    Sends (q+p) (rate q p u v) (twist q p) (-twist q p) (exchangeSeries P d 1) where
  unit := h.initial hd 1
  stable := stable_projectors h.comm
  swap a := by
    have he : rate q p u v a = ((2:ℂ)*Complex.I*d) • q a + v • (q+p) a := by
      rw [← hu,rate,Pi.add_apply,smul_add,sub_smul]
      abel
    have hh := (stable_projectors (d:=d) h.comm).scale v a
    rw [he,Pi.neg_apply,pencil,pencil,map_add,add_right_comm,
      add_right_comm _ (C (v • (q+p) a)),add_mul,mul_add (exchangeSeries P d 1)]
    exact congrArg₂ (·+·) (h.equation hd a) hh.eq

end Ladder

end Kpz.Yangian.Corrected.Fundamental.Braid

