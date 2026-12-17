import Kpz.ThermalState.MarkFinite

/-!
# Stationary marked limits

Each outer interval contributes a bounded renewal factor and a
moving cutoff. Their pointwise limits are both the reciprocal mean
length. The free Gibbs normalization removes one of those two
factors. Polynomially bounded insertions are integrable because the
marked width has moments of every order.
-/

noncomputable section
open Finset Filter Topology
namespace Kpz.ThermalState.Block

theorem sum_marks {l r : ℕ} (f : Mark → ℂ)
    (h : ∀ m, ¬(Mark.left m ≤ l ∧ Mark.right m ≤ r) → f m = 0) :
    ∑' m, f m = ∑ i ∈ range (l+1), ∑ j ∈ range (r+1),
      (f (.inl (i,j)) + f (.inr (i,j))) := by
  let R := range (l+1) ×ˢ range (r+1)
  have hd : Disjoint (R.image Sum.inl : Finset Mark) (R.image Sum.inr) := by
    refine disjoint_left.mpr fun m h₁ h₂ => ?_
    obtain ⟨p,_,rfl⟩ := mem_image.mp h₁
    obtain ⟨q,_,hq⟩ := mem_image.mp h₂
    cases hq
  rw [tsum_eq_sum (s := R.image Sum.inl ∪ R.image Sum.inr)]
  · rw [sum_union hd, sum_image Sum.inl_injective.injOn, sum_image Sum.inr_injective.injOn,
      ← sum_add_distrib, sum_product]
  · intro m hm
    refine h m fun hp => hm ?_
    rcases m with ⟨i,j⟩|⟨i,j⟩
    · exact mem_union_left _ (mem_image.mpr ⟨(i,j), mem_product.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le hp.1), mem_range.mpr (Nat.lt_succ_of_le hp.2)⟩, rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(i,j), mem_product.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le hp.1), mem_range.mpr (Nat.lt_succ_of_le hp.2)⟩, rfl⟩)

namespace Law
variable (L : Law) {G : ℕ → List ℕ → ℂ}

def outside (l i : ℕ) : ℂ := if i ≤ l then (L.u (l-i):ℂ) else 0

theorem outside_bound (l i : ℕ) : ‖L.outside l i‖ ≤ L.c + L.K := by
  unfold outside
  split
  · rw [Complex.norm_of_nonneg (L.upos _).le]; exact L.upper _
  · rw [norm_zero]; exact add_nonneg L.cpos.le L.bound

theorem outside_tendsto (i : ℕ) :
    Tendsto (fun l => L.outside l i) atTop (𝓝 (L.c:ℂ)) := by
  refine (L.complex_converges.comp (tendsto_sub_atTop_nat i)).congr' ?_
  filter_upwards [eventually_ge_atTop i] with l hl
  exact (ite_eq_left hl).symm

theorem full_mark (hG : SeesBond G) (l r : ℕ) :
    L.allPieces G l (l+r+2) =
      ∑' m, (L.outside l (Mark.left m) * L.outside r (Mark.right m)) *
        ((L.markRaw m:ℂ) * Mark.eval G m) := by
  rw [sum_marks (l := l) (r := r), L.convolution_bond hG]
  · refine sum_congr rfl fun i hi => ?_
    rw [atFirst, Finset.mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hl := Nat.le_of_lt_succ (mem_range.mp hi)
    have hr := Nat.le_of_lt_succ (mem_range.mp hj)
    change (L.u (l-i):ℂ) * (L.both G i j * (L.u (r-j):ℂ)) =
      (L.outside l i * L.outside r j) * ((L.w (i+j+1):ℂ) * G i [i+j+1]) +
      (L.outside l i * L.outside r j) * (((L.w i * L.w j:ℝ):ℂ) * G i [i,j])
    rw [← mul_add, ← both, outside, outside, ite_eq_left hl, ite_eq_left hr]
    ring
  · intro m hm
    unfold outside
    split_ifs <;> first | exact False.elim (hm ⟨by assumption, by assumption⟩) | simp

theorem integrable {f : Mark → ℂ} {C : ℝ} {k : ℕ}
    (hf : ∀ m, ‖f m‖ ≤ C * (Mark.width m:ℝ)^k) :
    Summable (fun m => (L.markRaw m:ℂ) * f m) := by
  refine Summable.of_norm_bounded ((L.raw_moment k).mul_left C) fun m => ?_
  rw [norm_mul, Complex.norm_of_nonneg (L.raw_pos m).le, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hf m) (L.raw_pos m).le

theorem limit_of_mark (hG : SeesBond G)
    (hs : Summable (fun m => (L.markRaw m:ℂ) * Mark.eval G m))
    {l r : ℕ → ℕ} (hl : Tendsto l atTop atTop) (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => L.allPieces G (l n) (l n+r n+2)) atTop
      (𝓝 ((L.c:ℂ) * ∑' m, (L.mark m:ℂ) * Mark.eval G m)) := by
  have hp := add_nonneg L.cpos.le L.bound
  simp_rw [L.full_mark hG]
  have he (m : Mark) : (L.mark m:ℂ) * Mark.eval G m =
      (L.c:ℂ) * ((L.markRaw m:ℂ) * Mark.eval G m) := by
    rw [mark, Complex.ofReal_mul, mul_assoc]
  simp_rw [he, ← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence (hs.norm.mul_left ((L.c+L.K)*(L.c+L.K))) ?_ ?_
  · intro m
    have h := (((L.outside_tendsto (Mark.left m)).comp hl).mul
      ((L.outside_tendsto (Mark.right m)).comp hr)).mul_const
      ((L.markRaw m:ℂ) * Mark.eval G m)
    rw [mul_assoc] at h
    exact h
  · refine Eventually.of_forall fun n m => ?_
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (L.outside_bound _ _) (L.outside_bound _ _) (norm_nonneg _) hp)
      (norm_nonneg _)

theorem marked_sum (hG : SeesBond G)
    (hs : Summable (fun m => (L.markRaw m:ℂ) * Mark.eval G m))
    {l r : ℕ → ℕ} (hl : Tendsto l atTop atTop) (hr : Tendsto r atTop atTop)
    {z : ℂ} (ht : Tendsto (fun n => L.allPieces G (l n) (l n+r n+2)) atTop
      (𝓝 ((L.c:ℂ) * z))) :
    HasSum (fun m => (L.mark m:ℂ) * Mark.eval G m) z := by
  have h := tendsto_nhds_unique (L.limit_of_mark hG hs hl hr) ht
  have hw : Summable (fun m => (L.mark m:ℂ) * Mark.eval G m) := by
    simpa only [mark, Complex.ofReal_mul, mul_assoc] using hs.mul_left (L.c:ℂ)
  exact hw.hasSum_iff.mpr (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr L.cpos.ne') h)

end Law
end Kpz.ThermalState.Block
