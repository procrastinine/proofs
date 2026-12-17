import Kpz.ThermalState.BlockSplit

/-!
# Passing from finite renewals to stationary weights

The weight of the block at a typical site must be proportional
to its length. A scalar renewal identity shows that the proportionality
constant is precisely the limit of the finite renewal sequence.
-/

noncomputable section
open Finset Filter Topology
namespace Kpz.ThermalState.Block

/-- A moving upper endpoint causes no difficulty if the summands on
the triangle are dominated by one summable sequence. -/
theorem dominated_triangle {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ → ℕ → E} {g : ℕ → E} {B : ℕ → ℝ}
    (hs : Summable B) (hb : ∀ j, 0 ≤ B j)
    (h : ∀ n j, j ≤ n → ‖f n j‖ ≤ B j)
    (ht : ∀ j, Tendsto (fun n => f n j) atTop (𝓝 (g j))) :
    Summable g ∧ Tendsto (fun n => ∑ j ∈ range (n+1), f n j) atTop (𝓝 (∑' j, g j)) := by
  refine ⟨Summable.of_norm_bounded hs (fun j =>
    le_of_tendsto (ht j).norm ((eventually_ge_atTop j).mono fun n hn => h n j hn)), ?_⟩
  let F (n j : ℕ) := if j ≤ n then f n j else 0
  have he (n : ℕ) : ∑' j, F n j = ∑ j ∈ range (n+1), f n j := by
    rw [tsum_eq_sum (s := range (n+1))]
    · exact sum_congr rfl fun j hj => ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj))
    · exact fun j hj => ite_eq_right fun hj' => hj (mem_range.mpr (Nat.lt_succ_of_le hj'))
  simp_rw [← he]
  apply tendsto_tsum_of_dominated_convergence hs
  · intro j
    exact (ht j).congr' ((eventually_ge_atTop j).mono fun n hn => (ite_eq_left hn).symm)
  · refine Eventually.of_forall fun n j => ?_
    by_cases he : j ≤ n
    · rw [show F n j = f n j from ite_eq_left he]
      exact h n j he
    · rw [show F n j = 0 from ite_eq_right he, norm_zero]
      exact hb j

namespace Law
variable (L : Law)

theorem upper (n : ℕ) : L.u n ≤ L.c + L.K := by
  have h := (le_abs_self _).trans (L.error n)
  have h' := mul_le_mul_of_nonneg_left (pow_le_one₀ L.rate.le L.small.le (n := n)) L.bound
  linarith

theorem complex_converges : Tendsto (fun n => (L.u n:ℂ)) atTop (𝓝 (L.c:ℂ)) :=
  (Complex.continuous_ofReal.tendsto L.c).comp L.converges

theorem survival_mass (l : ℕ) : HasSum (fun j => L.w (l+j)) (L.survival l) := by
  simp_rw [Nat.add_comm l]
  have h := L.normalized.summable.sum_add_tsum_nat_add l
  rw [L.normalized.tsum_eq] at h
  have he : L.survival l = ∑' j, L.w (j+l) := by unfold survival; linarith
  rw [he]
  exact ((summable_nat_add_iff l).mpr L.normalized.summable).hasSum

theorem survival_identity (n : ℕ) :
    (∑ j ∈ range (n+1), L.u (n-j) * L.survival j) = 1 := by
  have h := L.solution (f := fun _ => 1) (g := fun i => (L.survival i : ℂ))
    (by intro i; simp [survival]) n
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using h.symm)

theorem survival_norm : L.c * ∑' l, L.survival l = 1 := by
  obtain ⟨_, h⟩ := dominated_triangle
    (f := fun n j => L.u (n-j) * L.survival j) (g := fun j => L.c * L.survival j)
    (L.survival_summable.mul_left (L.c+L.K))
    (fun j => mul_nonneg (add_nonneg L.cpos.le L.bound) (L.survival_nonneg j))
    (fun n j _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (L.upos _).le (L.survival_nonneg _))]
      exact mul_le_mul_of_nonneg_right (L.upper _) (L.survival_nonneg _))
    (fun j => (L.converges.comp (tendsto_sub_atTop_nat j)).mul_const _)
  simp_rw [L.survival_identity, tsum_mul_left] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- The stationary joint law of the number of sites strictly to the
left and right of the origin in the block through the origin. -/
def joint (p : ℕ × ℕ) := L.c * L.w (p.1+p.2)

theorem joint_mass : HasSum L.joint 1 := by
  have he (l : ℕ) : HasSum (fun j => L.joint (l,j)) (L.c * L.survival l) :=
    (L.survival_mass l).mul_left _
  have hs : Summable L.joint := by
    apply (summable_prod_of_nonneg (f := L.joint) (fun p => mul_nonneg L.cpos.le (L.wpos _).le)).mpr
    refine ⟨fun l => (he l).summable, ?_⟩
    simp_rw [fun l => (he l).tsum_eq]
    exact L.survival_summable.mul_left _
  have ht := hs.tsum_prod
  simp_rw [fun l => (he l).tsum_eq, tsum_mul_left, L.survival_norm] at ht
  exact ht ▸ hs.hasSum

theorem mean : HasSum (fun j => ((j+1 : ℕ) : ℝ)*L.w j) L.c⁻¹ := by
  let f (p : ℕ × ℕ) := if p.1 ≤ p.2 then L.w p.2 else 0
  have hr (l : ℕ) : HasSum (fun j => f (l,j)) (L.survival l) := by
    have ht : HasSum (fun j => f (l,j+l)) (L.survival l) := by
      simpa [f, Nat.add_comm l] using L.survival_mass l
    have hs : Summable (fun j => f (l,j)) := (summable_nat_add_iff l).mp ht.summable
    have he := hs.sum_add_tsum_nat_add l
    rw [ht.tsum_eq, sum_eq_zero (fun i hi => ite_eq_right (not_le.mpr (mem_range.mp hi))),
      zero_add] at he
    exact he.symm ▸ hs.hasSum
  have hc (j : ℕ) : ∑' l, f (l,j) = ((j+1 : ℕ) : ℝ)*L.w j := by
    rw [tsum_eq_sum (s := range (j+1))]
    · rw [sum_congr rfl (g := fun _ => L.w j)
        (fun i hi => ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi)))]
      rw [sum_const, card_range, nsmul_eq_mul]
    · exact fun i hi => ite_eq_right fun hij => hi (mem_range.mpr (Nat.lt_succ_of_le hij))
  have hs : Summable f := by
    apply (summable_prod_of_nonneg (f := f) (by
      intro p; unfold f; split <;> simp [le_of_lt (L.wpos _)])).mpr
    refine ⟨fun l => (hr l).summable, ?_⟩
    simp_rw [fun l => (hr l).tsum_eq]
    exact L.survival_summable
  have hsum : Summable (fun j => ∑' l, f (l,j)) := hs.prod_symm.prod
  have hcomm := Summable.tsum_comm (f := fun l j => f (l,j)) hs
  simp_rw [hc] at hsum hcomm
  simp_rw [fun l => (hr l).tsum_eq] at hcomm
  have he : ∑' l, L.survival l = L.c⁻¹ := by
    apply mul_left_cancel₀ L.cpos.ne'
    rw [L.survival_norm, mul_inv_cancel₀ L.cpos.ne']
  rw [← he, ← hcomm]
  exact hsum.hasSum

end Law
end Kpz.ThermalState.Block
