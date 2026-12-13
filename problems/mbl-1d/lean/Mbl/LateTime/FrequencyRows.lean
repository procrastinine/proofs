module

public import Mbl.Probability.Packing
public import Mbl.LateTime.PairGap

/-!
# Summable rows for separated frequencies

Frequencies may coincide, with bounded multiplicity. After omitting
all coincidences, the inverse-square row bound depends only on this
multiplicity and the separation. For symmetric coefficient bounds one
row estimate controls the entire Fourier sum.
-/

@[expose] public section
noncomputable section

open Finset

namespace Mbl.LateTime

variable {α : Type*} [Fintype α] {e d : α → ℝ} {δ K : ℝ} {m : ℕ}

private lemma separated_points (s : Finset ℝ) (x : s) (hδ : 0 < δ)
    (he : ∀ y z : s, y ≠ z → δ ≤ |y.val - z.val|) :
    ∑ y ∈ s, (δ / |x.val - y|)^2 ≤ 4 := by
  let v : EuclideanSpace ℝ s := WithLp.toLp 2 fun y => δ / |x.val - y.val|
  have hv (y : s) : ‖v y‖ = δ / |x.val - y.val| :=
    abs_of_nonneg (by positivity)
  have hh := Probability.off_diagonal_sum (fun y : s => y.val) v (η := 2) hδ x he
    (fun y => by
      rw [hv, abs_sub_comm, div_self (by norm_num : (2:ℝ) ≠ 0), one_mul]
      by_cases hy : x = y
      · subst y
        simpa only [sub_self, abs_zero, div_zero, zero_mul] using hδ.le
      · rw [div_mul_cancel₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr (fun h => hy (Subtype.ext h.symm))))])
  rw [sum_erase_eq_sub (mem_univ x)] at hh
  simp only [hv, sub_self, abs_zero, div_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at hh
  rw [← sum_attach, attach_eq_univ]
  exact hh.trans_eq (by norm_num)

theorem frequency_row (hδ : 0 < δ) (he : ∀ a b, e a ≠ e b → δ ≤ |e a - e b|)
    (hm : ∀ a, (univ.filter (fun b => e b = e a)).card ≤ m) (a : α) :
    ∑ b, (δ / |e a - e b|)^2 ≤ 4 * (m:ℝ) := by
  let s := univ.image e
  let x : s := ⟨e a, mem_image_of_mem _ (mem_univ _)⟩
  have hs (y z : s) (hne : y ≠ z) : δ ≤ |y.val - z.val| := by
    obtain ⟨b,_,hy⟩ := mem_image.mp y.property
    obtain ⟨c,_,hz⟩ := mem_image.mp z.property
    rw [← hy, ← hz]
    exact he b c (fun h => hne (Subtype.ext (hy.symm.trans (h.trans hz))))
  have hh (b : α) (hb : b ∈ univ) : e b ∈ s := mem_image_of_mem _ hb
  rw [← sum_fiberwise_of_maps_to' hh (fun t => (δ / |e a - t|)^2), mul_comm 4]
  apply (le_trans _ (mul_le_mul_of_nonneg_left (separated_points s x hδ hs)
    (Nat.cast_nonneg m)))
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨b,_,rfl⟩ := mem_image.mp hy
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm b)) (sq_nonneg _)

theorem weighted_frequency_sum (hδ : 0 < δ)
    (he : ∀ a b, e a ≠ e b → δ ≤ |e a - e b|)
    (hm : ∀ a, (univ.filter (fun b => e b = e a)).card ≤ m)
    (hn : ∀ a, 0 ≤ d a) (hK : 0 ≤ K) :
    (∑ a, ∑ b, K * (δ / |e a - e b|)^2 * ((d a + d b)/2)) ≤
      K * (4 * (m:ℝ)) * ∑ a, d a := by
  let q := fun a b => (δ / |e a - e b|)^2
  let w := fun a b => K * q a b * d a
  have hw (a b) : K * (δ / |e a - e b|)^2 * ((d a+d b)/2) =
      (w a b + w b a)/2 := by
    simp only [w, q, abs_sub_comm (e b) (e a)]
    ring
  have heq : (∑ a, ∑ b, w b a) = ∑ a, ∑ b, w a b := sum_comm
  simp_rw [hw, ← sum_div, sum_add_distrib]
  rw [heq, add_self_div_two, mul_sum]
  refine sum_le_sum fun a _ => ?_
  unfold w
  rw [← sum_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (frequency_row hδ he hm a) hK) (hn a)

end Mbl.LateTime
