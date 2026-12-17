import Kpz.ThermalPressure.LazyCellCasimir

/-!
# Quantitative period two for the root of a grouped transfer
-/

noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.LaxFamily Kpz.Lax
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Gap Kpz.Profile.Casimir
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalPressure.HalfLine

namespace OddCell

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  {M B X Y Z : Matrix α α ℂ} {r D c ε : ℝ}

open Kpz.Yangian Kpz.Rows Kpz.Rows.Gate Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary
open Kpz.Yangian.Cells

variable {d m j : ℕ} [NeZero d] {R : Gate α d}

local notation "C" => Kpz.ThermalCurrent.Quadratic.singleton


variable {V : PairM α (Fin d)} {U : ℝ}

lemma repeat_two [NeZero m] (hm : 2 ≤ m) (hu : 0 ≤ U) (h : Shape R.R V)
    (hb : ∀ j : ℕ, hn (adM V (auxHom α (Fin d) ((C R ^ j) X))) ≤
      Real.sqrt d * (U * hn X)) :
    hn ((C R ^ 2) X - X)^2 ≤ 472 * (size (cellGate R m) X + U * hn X) * hn X := by
  let W := fun i : ℕ => auxHom α (Fin d) ((C R ^ i) X)
  let ε := Real.sqrt d * (size (cellGate R m) X + U * hn X)
  have he (j : ℕ) : hn (adM V (W j)) ≤ ε :=
    (hb j).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left size_nonneg) (Real.sqrt_nonneg _))
  have hs (j : ℕ) (hj : j < m) : hn (R.R*W (j+1) - W j * R.R) ≤ ε :=
    (step_error R m X hj).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg hu (hn_nonneg _))) (Real.sqrt_nonneg _))
  have ha (j : ℕ) : hn (W j) ≤ Real.sqrt d * hn X := by
    dsimp only [W]
    rw [hn_auxHom,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (by simpa only [pow_zero] using! decreasing R X (Nat.zero_le j)) (Real.sqrt_nonneg _)
  have ht := h.restore (he 0) (he 1) (he 2) (hs 0 (by omega)) (hs 1 hm)
    (ha 0) (ha 1) (ha 2)
  dsimp only [W,ε] at ht
  rw [← map_sub,hn_auxHom,Fintype.card_fin,pow_zero,one_apply_eq_self] at ht
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr (NeZero.pos d))
  rw [← Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) d)]  
  convert ht using 1 <;> ring

lemma progression (R : Gate α d) (X : Matrix α α ℂ) (a b j : ℕ) :
    hn ((C R ^ (b*j+a)) X - (C R ^ a) X) ≤ j * hn ((C R ^ b) X - X) := by
  induction j with
  | zero => simp [hn]
  | succ j ih =>
    have hk : hn ((C R ^ (b*(j+1)+a)) X - (C R ^ (b*j+a)) X) ≤ hn ((C R ^ b) X - X) := by
      rw [show b*(j+1)+a = b*j+a+b by ring,pow_add,mul_apply_eq_comp,← map_sub]
      simpa only [pow_zero] using! decreasing R ((C R ^ b) X-X) (Nat.zero_le (b*j+a))
    rw [← sub_add_sub_cancel _ ((C R ^ (b*j+a)) X) ((C R ^ a) X)]
    apply (hn_add_le _ _).trans
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact add_le_add ih hk

lemma one_return (R : Gate α d) (m : ℕ) [NeZero m] (X : Matrix α α ℂ)
    (hm : Odd m) : hn (C R X - X) ≤ m * hn ((C R ^ 2) X - X) + size (cellGate R m) X := by
  obtain ⟨k,hk⟩ := hm
  have h := progression R X 1 2 k
  rw [← hk,pow_one] at h
  rw [← sub_add_sub_cancel _ ((C R ^ m) X) X]
  apply (hn_add_le _ _).trans
  refine add_le_add ?_ (period_error R m X)
  rw [← hn_neg,neg_sub]
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (hn_nonneg _))

lemma sum_distance (R : Gate α d) (m : ℕ) (X : Matrix α α ℂ) :
    (m:ℝ) * hn X ≤ hn (∑ i ∈ range m, (C R ^ i) X) + (m:ℝ)^2 * hn (C R X - X) := by
  let S := ∑ i ∈ range m, (C R ^ i) X
  have ht : hn (S - (m:ℂ) • X) ≤ (m:ℝ)^2 * hn (C R X - X) := by
    rw [show S - (m:ℂ) • X = ∑ i ∈ range m, ((C R ^ i) X - X) by
      rw [sum_sub_distrib,sum_const,card_range,Nat.cast_smul_eq_nsmul]]
    calc
      _ ≤ ∑ i ∈ range m, hn ((C R ^ i) X - X) := hn_sum_le _ _
      _ ≤ ∑ _i ∈ range m, (m:ℝ)*hn (C R X - X) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h := progression R X 0 1 i
        rw [one_mul,add_zero,pow_zero,one_apply_eq_self,pow_one] at h
        exact h.trans (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (mem_range.mp hi).le) (hn_nonneg _))
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc,sq]
  have hr := (sub_hn S (S - (m:ℂ) • X)).trans (add_le_add le_rfl ht)
  rwa [sub_sub_cancel,hn_smul,Complex.norm_natCast] at hr


end OddCell

end Kpz.ThermalPressure.HalfLine
