import Kpz.ThermalState.Mark

/-!
# Normalization and moments for a marked bond

The two ways a bond can be covered have a common exponential tail in
their total width. At each fixed left margin their combined mass is
the stationary weight of that margin for the first site alone.
-/

noncomputable section
open Finset Filter Topology
namespace Kpz.ThermalState.Block

theorem width_moment {r : ℝ} (hr : 0 < r) (hr' : r < 1) (k : ℕ) :
    Summable (fun p : ℕ × ℕ => r^(p.1+p.2+2) * ((p.1+p.2+2 : ℕ) : ℝ)^k) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one k (r := r)
    (by rwa [Real.norm_of_nonneg hr.le])
  let f (n : ℕ) := ((n+1 : ℕ):ℝ)^k * r^(n+1)
  have hf : Summable f := (summable_nat_add_iff 1).mpr hs
  have hp : 0 ≤ f := fun n => mul_nonneg (by positivity) (pow_nonneg hr.le _)
  refine ((hf.mul_of_nonneg hf hp hp).mul_left (2^k)).of_nonneg_of_le
    (fun _ => mul_nonneg (pow_nonneg hr.le _) (by positivity)) ?_
  rintro ⟨i,j⟩
  have hb : ((i+j+2:ℕ) : ℝ) ≤ 2 * ((i+1:ℕ):ℝ) * ((j+1:ℕ):ℝ) := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg (α := ℝ) j)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb k)
    (pow_nonneg hr.le (i+j+2))).trans_eq ?_
  change r^(i+j+2) * _ = 2^k * (f i * f j)
  rw [show i+j+2 = i+1+(j+1) by omega, pow_add, mul_pow, mul_pow]
  unfold f; ring

namespace Law
variable (L : Law)

theorem geometric :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ n, L.w n ≤ C * r^(n+1) := by
  obtain ⟨s,hs,h⟩ := L.exponential_moment
  let C := ∑' n, L.w n * s^(n+1)
  have hp := zero_lt_one.trans hs
  have he (n : ℕ) : L.w n * s^(n+1) ≤ C :=
    h.le_tsum n (fun _ _ => mul_nonneg (L.wpos _).le (pow_nonneg hp.le _))
  have hc := lt_of_lt_of_le (mul_pos (L.wpos 0) (pow_pos hp _)) (he 0)
  refine ⟨C,s⁻¹,hc,inv_pos.mpr hp,inv_lt_one_of_one_lt₀ hs,fun n => ?_⟩
  rw [inv_pow, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hp _)).mpr (he n)

theorem length_moment (k : ℕ) :
    Summable (fun i => L.w i * ((i+1:ℕ):ℝ)^k) := by
  obtain ⟨C,r,hC,hr,hr',h⟩ := L.geometric
  have hs := summable_pow_mul_geometric_of_norm_lt_one k (r := r)
    (by rwa [Real.norm_of_nonneg hr.le])
  apply (((summable_nat_add_iff 1).mpr hs).mul_left C).of_nonneg_of_le
    (fun _ => mul_nonneg (L.wpos _).le (by positivity))
  intro i
  exact (mul_le_mul_of_nonneg_right (h i) (by positivity : 0 ≤ ((i+1:ℕ):ℝ)^k)).trans_eq
    (by ring)

theorem raw_geometric :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ m, L.markRaw m ≤ C * r^(Mark.width m) := by
  obtain ⟨C,r,hC,hr,hr',h⟩ := L.geometric
  refine ⟨C+C*C,r,by positivity,hr,hr',?_⟩
  rintro (⟨i,j⟩|⟨i,j⟩)
  · exact (h (i+j+1)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hC.le hC.le))
        (pow_nonneg hr.le _))
  · change L.w i * L.w j ≤ (C+C*C) * r^(i+j+2)
    refine (mul_le_mul (h i) (h j) (L.wpos j).le (mul_nonneg hC.le (pow_nonneg hr.le _))).trans ?_
    rw [show i+j+2 = i+1+(j+1) by omega, pow_add r (i+1) (j+1), mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (by positivity)

theorem raw_moment (k : ℕ) :
    Summable (fun m => L.markRaw m * (Mark.width m:ℝ)^k) := by
  obtain ⟨C,r,hC,hr,hr',h⟩ := L.raw_geometric
  have hs : Summable (fun m => C * (r^(Mark.width m) * (Mark.width m:ℝ)^k)) :=
    Summable.sum _ ((width_moment hr hr' k).mul_left C) ((width_moment hr hr' k).mul_left C)
  refine hs.of_nonneg_of_le (fun m => mul_nonneg (L.raw_pos m).le (by positivity)) fun m => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h m) (by positivity)

theorem mark_moment (k : ℕ) :
    Summable (fun m => L.mark m * (Mark.width m:ℝ)^k) := by
  simpa only [mark, mul_assoc] using (L.raw_moment k).mul_left L.c

theorem mark_summable : Summable L.mark := by simpa using L.mark_moment 0

theorem mark_row (i : ℕ) :
    HasSum (fun j => L.mark (.inl (i,j)) + L.mark (.inr (i,j))) (L.c * L.survival i) := by
  have h := ((L.survival_mass (i+1)).add (L.normalized.mul_left (L.w i))).mul_left L.c
  simp only [L.decrease, mul_one, sub_add_cancel, mul_add] at h
  refine h.congr_fun fun j => ?_
  rw [mark_single, mark_crossing, show i+j+1 = i+1+j by omega]

theorem mark_mass : HasSum L.mark 1 := by
  have hl := L.mark_summable.comp_injective (i := Sum.inl) Sum.inl_injective
  have hr := L.mark_summable.comp_injective (i := Sum.inr) Sum.inr_injective
  rw [L.mark_summable.hasSum_iff, Summable.tsum_sum hl hr]
  have h := hl.add hr
  have he : ∑' p, (L.mark (.inl p) + L.mark (.inr p)) = 1 := by
    change ∑' p, ((L.mark ∘ Sum.inl) p + (L.mark ∘ Sum.inr) p) = 1
    rw [h.tsum_prod]
    change ∑' i, ∑' j, (L.mark (.inl (i,j)) + L.mark (.inr (i,j))) = 1
    simp_rw [fun i => (L.mark_row i).tsum_eq, tsum_mul_left, L.survival_norm]
  exact (hl.tsum_add hr).symm.trans he

end Law
end Kpz.ThermalState.Block
