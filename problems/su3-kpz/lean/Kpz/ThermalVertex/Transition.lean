import Kpz.LaxFamily.SectorChain

/-!
# Stability of absorption under changes of transition probabilities

A finite chain which absorbs at zero continues to do so if every
positive transition is retained. An explicit construction turns an
old supersolution m into a new one. Every nonzero state has a move
strictly decreasing m, so a sufficiently steep concave function of m
makes that move dominate the contributions of all upward jumps.
-/

noncomputable section
open Finset Filter Topology

namespace Kpz.ThermalVertex

variable {ι : Type*} [Fintype ι] {P Q : ι → ι → ℝ} {m : ι → ℝ}

theorem decreasing_move (i : ι) (hp : ∀ j, 0 ≤ P i j)
    (hr : ∑ j, P i j = 1) (hs : 1 + ∑ j, P i j * m j ≤ m i) :
    ∃ j, 0 < P i j ∧ m j < m i := by
  by_contra! h
  have hd : m i ≤ ∑ j, P i j * m j := by
    calc
      _ = (∑ j, P i j) * m i := by rw [hr,one_mul]
      _ ≤ _ := by
        rw [sum_mul]
        refine sum_le_sum fun j _ => ?_
        rcases (hp j).eq_or_lt with hj|hj
        · rw [← hj,zero_mul,zero_mul]
        exact mul_le_mul_of_nonneg_left (h j hj) hj.le
  linarith

theorem exponential_gain (i : ι) (hq : ∀ j, 0 ≤ Q i j)
    (hj : ∃ j, 0 < Q i j ∧ m j < m i) :
    ∀ᶠ D : ℝ in atTop, 2 * Real.exp (-D*m i) ≤
      ∑ j, Q i j * Real.exp (-D*m j) := by
  obtain ⟨j,hp,hm⟩ := hj
  have h : Tendsto (fun D => Q i j * Real.exp (D * (m i - m j))) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (sub_pos.mpr hm))).const_mul_atTop hp
  filter_upwards [h.eventually (eventually_ge_atTop 2)] with D hD
  calc
    _ ≤ Q i j * Real.exp (D * (m i - m j)) * Real.exp (-D*m i) :=
      mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le
    _ = Q i j * Real.exp (-D*m j) := by
      rw [mul_assoc,← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := single_le_sum (f := fun j => Q i j * Real.exp (-D*m j))
      (fun l _ => mul_nonneg (hq l) (Real.exp_pos _).le) (mem_univ j)

theorem supersolution [Zero ι] (hp : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j = 1) (hz : m 0 = 0) (hm : ∀ i, 0 ≤ m i)
    (hs : ∀ i, i ≠ 0 → 1 + ∑ j, P i j * m j ≤ m i)
    (hq : ∀ i j, 0 ≤ Q i j) (ht : ∀ i, ∑ j, Q i j = 1)
    (h : ∀ i j, 0 < P i j → 0 < Q i j) :
    ∃ (C : ℝ) (n : ι → ℝ), 1 ≤ C ∧ n 0 = 0 ∧ (∀ i, 0 ≤ n i) ∧
      (∀ i, i ≠ 0 → 1 + ∑ j, Q i j * n j ≤ n i) ∧ ∀ i, n i ≤ C := by
  have he : ∀ᶠ D : ℝ in atTop, ∀ i, i ≠ 0 →
      2 * Real.exp (-D*m i) ≤ ∑ j, Q i j * Real.exp (-D*m j) := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i = 0
    · exact Eventually.of_forall fun _ h => (h hi).elim
    obtain ⟨j,hp',hj⟩ := decreasing_move i (hp i) (hr i) (hs i hi)
    exact (exponential_gain i (hq i) ⟨j,h i j hp',hj⟩).mono fun _ h _ => h
  obtain ⟨D,hD,he'⟩ := ((eventually_ge_atTop 0).and he).exists
  obtain ⟨C,hC,hc⟩ := ((eventually_ge_atTop 1).and
    (eventually_all.mpr fun i => eventually_ge_atTop (Real.exp (D*m i)))).exists
  let n (i : ι) := C - C * Real.exp (-D*m i)
  have hC' := zero_lt_one.trans_le hC
  refine ⟨C,n,hC,by simp [n,hz],?_,?_,?_⟩
  · intro i
    exact sub_nonneg.mpr (mul_le_of_le_one_right hC'.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD) (hm i))))
  · intro i hi
    have h₁ : 1 ≤ C * Real.exp (-D*m i) := by
      rw [neg_mul,Real.exp_neg,← div_eq_mul_inv]
      exact (one_le_div (Real.exp_pos _)).mpr (hc i)
    have h₂ := mul_le_mul_of_nonneg_left (he' i hi) hC'.le
    have h₃ : ∑ j, Q i j * n j = C - C * ∑ j, Q i j * Real.exp (-D*m j) := by
      simp only [n,mul_sub,sum_sub_distrib,← sum_mul,ht,one_mul,mul_sum]
      exact congrArg (fun a => C - a) (sum_congr rfl fun j _ => mul_left_comm _ _ _)
    rw [h₃]
    unfold n
    linarith
  · intro i
    exact sub_le_self _ (mul_nonneg hC'.le (Real.exp_pos _).le)

end Kpz.ThermalVertex
