import Kpz.ThermalCells.Balance
import Kpz.ThermalTransport.Cut

/-!
# The current through different cuts of a cell

The currents through two cuts in the same cell differ by the change of the
charge between them, which is bounded in time. The variance of the
integrated current per site and the one at the end of a cell therefore have
the same growth.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace Kpz.ThermalTransport.Equilibrium

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : Equilibrium H} {m : ℕ} [NeZero m]

open Offset

/-- A vector that is invariant under translation is zero, by clustering. -/
lemma invariant_zero {w : H} (h : E.T (-1) w = w) : w = 0 := by
  have h₁ (n : ℕ) : E.T n w = w := by
    induction n with
    | zero => exact E.zero w
    | succ n ih =>
      have h₂ : E.T ((n+1:ℕ):ℤ) w = E.T n (E.T 1 w) := by rw [E.add]; push_cast; rfl
      have h₃ : E.T 1 w = w := by
        conv_lhs => rw [← h]
        rw [E.add,add_neg_cancel,E.zero]
      rw [h₂,h₃,ih]
  have h₂ := E.cluster w w
  simp only [h₁] at h₂
  exact inner_self_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h₂)

namespace Balance
variable (B : E.Balance m)

omit [NeZero m] in
lemma split_cut (i : Fin m) :
    B.cut i = (∑ j ∈ Ioi i, (E.T (-1) (B.a j) - B.b j)) + ∑ j, B.a j := by
  have h : ∑ j, B.b j = ∑ j ∈ Iic i, B.b j + ∑ j ∈ Ioi i, B.b j := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun j h₁ h₂ => by
      rw [mem_Iic] at h₁; rw [mem_Ioi] at h₂; exact absurd h₁ (not_le.mpr h₂))]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [mem_univ,mem_union,mem_Iic,mem_Ioi,le_or_gt]
  rw [cut,B.equal,h,Finset.sum_sub_distrib,map_sum]
  abel

omit [NeZero m] in
/-- The current of a charge that is the sum of the charges in a cell is the one at the last
cut. -/
lemma current_eq (A : Charge E) (hA : A.q = ∑ i, B.q i) : A.j = ∑ j, B.a j := by
  have h₁ := A.equation 0
  have h₂ : HasDerivAt (fun s => E.U s A.q)
      (E.T (-1) (E.U 0 (∑ j, B.a j)) - E.U 0 (∑ j, B.a j)) 0 := by
    have h₃ := HasDerivAt.fun_sum (u := univ) fun i _ => B.equation i 0
    simp only [E.time_zero,Finset.sum_sub_distrib,← map_sum,← B.equal,← hA] at h₃ ⊢
    exact h₃
  have h₃ := h₁.unique h₂
  simp only [E.time_zero] at h₃
  refine sub_eq_zero.mp (invariant_zero (E := E) ?_)
  rw [map_sub]
  rw [sub_eq_sub_iff_sub_eq_sub] at h₃
  exact h₃

omit [NeZero m] in
/-- The integrated current through the cut `i` of a cell. -/
lemma integrated_cut (A : Charge E) (hA : A.q = ∑ i, B.q i) (i : Fin m) (t : ℝ) :
    ∫ u in (0:ℝ)..t, E.U u (B.cut i) =
      (∑ j ∈ Ioi i, (E.U t (B.q j) - B.q j)) + A.dynamics.transfer t := by
  have hc (v : H) : IntervalIntegrable (fun u => E.U u v) volume 0 t :=
    (E.group.cont v).intervalIntegrable _ _
  have h₁ (j : Fin m) : ∫ u in (0:ℝ)..t, E.U u (E.T (-1) (B.a j) - B.b j) =
      E.U t (B.q j) - B.q j := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => B.equation j u) (hc _)
    rw [this,E.time_zero]
  have h₂ : A.dynamics.transfer t = ∫ u in (0:ℝ)..t, E.U u (∑ j, B.a j) := by
    rw [← B.current_eq A hA]; rfl
  rw [B.split_cut i,h₂]
  simp only [map_add,map_sum]
  rw [intervalIntegral.integral_add
    (by simpa only [Finset.sum_fn] using IntervalIntegrable.sum _ fun j _ => hc _)
    (by simpa only [Finset.sum_fn] using IntervalIntegrable.sum _ fun j _ => hc _),
    intervalIntegral.integral_finsetSum fun j _ => hc _]
  congr 1
  exact Finset.sum_congr rfl fun j _ => h₁ j

/-- **The integrated current per site and the one at the end of a cell differ by a bounded
amount.** -/
theorem transfer_compare (hp : 0 < (E.phi (∑ i, B.q i) (∑ i, B.q i) 0 0).re) (A : Charge E)
    (hA : A.q = ∑ i, B.q i) : ∃ C : ℝ, ∀ t : ℝ,
      |‖(B.charge hp).dynamics.transfer t‖ - ‖A.dynamics.transfer t‖| ≤ C := by
  obtain ⟨M,hM⟩ : ∃ M, M = ∑ j, ‖B.q j‖ := ⟨_,rfl⟩
  refine ⟨∑ _i : Fin m, ‖weight m‖*(2*M),fun t => ?_⟩
  obtain ⟨z,hz⟩ : ∃ z, z = A.dynamics.transfer t := ⟨_,rfl⟩
  obtain ⟨P,hP⟩ : ∃ P : Fibres m H, P = averaged (fun _ : Fin m => z) := ⟨_,rfl⟩
  have hn : ‖P‖ = ‖z‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2]
    have h₁ : ‖weight m‖^2 = (m:ℝ)⁻¹ := by
      have h₂ := weight_square m
      rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq] at h₂
      apply Complex.ofReal_injective
      rw [h₂,Complex.ofReal_inv,Complex.ofReal_natCast]
    have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    simp only [hP,averaged_apply,norm_smul,mul_pow,h₁]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
      mul_inv_cancel₀ hm,one_mul]
  have hcomp (i : Fin m) : ((B.charge hp).dynamics.transfer t - P) i =
      weight m • ∑ j ∈ Ioi i, (E.U t (B.q j) - B.q j) := by
    have hi : IntervalIntegrable (fun u => (B.charge hp).dynamics.current u) volume 0 t :=
      (B.charge hp).dynamics.continuous.intervalIntegrable _ _
    have h₁ := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin m => H) i).intervalIntegral_comp_comm hi
    have h₂ : (B.charge hp).dynamics.transfer t i =
        ∫ u in (0:ℝ)..t, weight m • E.U u (B.cut i) := by
      refine h₁.symm.trans (intervalIntegral.integral_congr fun u _ => ?_)
      change E.U u (weight m • B.cut i) = _
      rw [map_smul]
    change (B.charge hp).dynamics.transfer t i - P i = _
    rw [h₂,intervalIntegral.integral_smul,B.integrated_cut A hA i t,hP,averaged_apply,← smul_sub,
      ← hz,add_sub_cancel_right]
  rw [← hz,← hn]
  have hsum (x : Fibres m H) : ‖x‖ ≤ ∑ i, ‖x i‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ => norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _
  refine (abs_norm_sub_norm_le _ _).trans ((hsum _).trans ?_)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hcomp i,norm_smul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  rw [hM,Finset.mul_sum]
  refine (Finset.sum_le_sum fun j _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Ioi i)) fun j _ _ => by positivity)
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [E.group.norm_map]
  ring

/-- A power law for the variance of the integrated current per site gives the same law at the end
of a cell. -/
theorem variance_compare (hp : 0 < (E.phi (∑ i, B.q i) (∑ i, B.q i) 0 0).re) (A : Charge E)
    (hA : A.q = ∑ i, B.q i) {a c : ℝ} (ha : 0 < a)
    (h : Tendsto (fun t : ℝ => ‖(B.charge hp).dynamics.transfer t‖^2/t^(2*a)) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ => ‖A.dynamics.transfer t‖^2/t^(2*a)) atTop (𝓝 c) := by
  obtain ⟨C,hC⟩ := B.transfer_compare hp A hA
  have hsq (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) : f t^2/t^(2*a) = (f t/t^a)^2 := by
    rw [div_pow,← Real.rpow_natCast (t^a),← Real.rpow_mul ht.le]
    congr 2
    push_cast
    ring
  have h₁ : Tendsto (fun t : ℝ => ‖(B.charge hp).dynamics.transfer t‖/t^a) atTop
      (𝓝 (Real.sqrt c)) := by
    refine (h.sqrt).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [hsq (fun t => ‖(B.charge hp).dynamics.transfer t‖) ht,Real.sqrt_sq (by positivity)]
  have h₂ : Tendsto (fun t : ℝ => ‖A.dynamics.transfer t‖/t^a -
      ‖(B.charge hp).dynamics.transfer t‖/t^a) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_rpow_atTop ha).const_div_atTop C)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have h₃ : 0 < t^a := Real.rpow_pos_of_pos ht _
    rw [← sub_div,Real.norm_eq_abs,abs_div,abs_of_pos h₃,abs_sub_comm]
    exact div_le_div_of_nonneg_right (hC t) h₃.le
  have h₃ := (h₂.add h₁).pow 2
  have hc : 0 ≤ c := ge_of_tendsto h ((eventually_gt_atTop (0:ℝ)).mono fun t ht => by positivity)
  rw [zero_add,Real.sq_sqrt hc] at h₃
  refine h₃.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [sub_add_cancel,hsq (fun t => ‖A.dynamics.transfer t‖) ht]

end Balance
end Kpz.ThermalTransport.Equilibrium
