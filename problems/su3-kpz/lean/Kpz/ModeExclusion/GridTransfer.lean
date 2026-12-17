import Kpz.ModeExclusion.GridSpin

/-!
# The role of conservation in a spatial sum

A transfer across the two endpoints has bounded second moment for
each fixed time. Dividing by the square root of the window size
makes its contribution vanish. This applies to a scalar density
as well as to spin. For spin it eliminates the cubic terms.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A B : ℝ → H} {U : ℝ → H →ₗᵢ[ℝ] H} {r M : ℝ}

def Conserved (U : ℝ → H →ₗᵢ[ℝ] H) (A : ℝ → H) : Prop :=
  ∀ t, 0 ≤ t → Tendsto (fun N => ‖U t (pulse A N) - U 0 (pulse A N)‖) atTop (𝓝 0)

lemma small_transfer {X : ℕ → H} {C : ℝ} (h : ∀ n, ‖X n‖ ≤ C) :
    Tendsto (fun n : ℕ => ‖(Real.sqrt n)⁻¹ • X n‖) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => C / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  rw [norm_smul,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (h _) (by positivity)

lemma conserved_of_transfer (h : ∀ t, 0 ≤ t → ∃ C : ℝ, ∀ n : ℕ,
    ‖U t (∑ i ∈ range n, A i) - U 0 (∑ i ∈ range n, A i)‖ ≤ C) : Conserved U A := by
  intro t ht
  obtain ⟨C,hC⟩ := h t ht
  simpa only [pulse,map_smul,smul_sub] using
    small_transfer (X:=fun n => U t (∑ i ∈ range n,A i)-U 0 (∑ i ∈ range n,A i)) hC

lemma conserved_of_cuts (Y : ℝ → ℕ → H)
    (h : ∀ t, 0 ≤ t → ∀ i : ℕ, U t (A i) - U 0 (A i) = Y t (i+1) - Y t i)
    (hb : ∀ t, 0 ≤ t → ∀ i : ℕ, ‖Y t i‖ ≤ ‖Y t 0‖) : Conserved U A := by
  refine conserved_of_transfer fun t ht => ⟨2*‖Y t 0‖,fun n => ?_⟩
  rw [map_sum,map_sum,← sum_sub_distrib]
  simp only [h t ht,sum_range_sub]
  exact (norm_sub_le _ _).trans (by linarith [hb _ ht n])

/-- Normalized sums of one scalar charge over integer endpoints.
The static information only concerns single unit intervals. -/
theorem witness_of_density (Y : ℕ → H) {c σ : ℝ}
    (hn : 0 ≤ σ)
    (hs : ∀ i j : ℕ, ⟪Y i,Y j⟫ = if i=j then σ^2 else 0)
    (hp : ∀ i j : ℕ, ⟪A i,Y j⟫ = if i=j then c else 0)
    (ht : ∀ t, 0 ≤ t → ∃ C : ℝ, ∀ n : ℕ, ‖U t (∑ i ∈ range n,Y i) - ∑ i ∈ range n,Y i‖ ≤ C) :
    Witness U A (fun n => (Real.sqrt n)⁻¹ • ∑ i ∈ range n, Y i) c σ where
  bound n := by
    have ho : ∀ i j, i ≠ j → ⟪Y i,Y j⟫ = 0 := fun i j e => by rw [hs,ite_eq_right e]
    have hY (i) : ‖Y i‖^2 = σ^2 := by rw [← real_inner_self_eq_norm_sq,hs,ite_eq_left rfl]
    by_cases hz : n = 0
    · simpa [hz] using hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    apply le_of_sq_le_sq _ hn
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt hn'.le,
      orthogonal_sum ho]
    simp only [hY,sum_const,card_range,nsmul_eq_mul,inv_mul_cancel_left₀ hn'.ne',le_refl]
  static := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [pulse,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,inv_pow,
      Real.sq_sqrt hn'.le,sum_inner]
    have he (i : ℕ) (hi : i ∈ range n) : ⟪A i,∑ j ∈ range n,Y j⟫ = c := by
      simp [inner_sum,hp,hi]
    rw [sum_congr rfl he,sum_const,card_range,nsmul_eq_mul,inv_mul_cancel_left₀ hn'.ne']
  conserved t ht' := by
    obtain ⟨C,hC⟩ := ht t ht'
    simpa only [map_smul,smul_sub] using
      small_transfer (X:=fun n => U t (∑ i ∈ range n,Y i)-∑ i ∈ range n,Y i) hC

lemma pulse_zero (hh : Homogeneous U A B) (h : ∀ x, ⟪A x,B 0⟫ = 0) (n : ℕ) :
    ⟪pulse A n,pulse B n⟫ = 0 := by
  have e (x y : ℝ) : ⟪A x,B y⟫ = 0 := by
    simpa only [correlation,zero_add,LinearIsometry.inner_map_map,h] using hh 0 0 le_rfl le_rfl x y
  simp [pulse_pair,e]

theorem Conserved.cubic (h : Conserved U A)
    (hb : WhiteBlock B 1 M) (ho : ∀ n, ⟪pulse A n,pulse B n⟫ = 0) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (pairGrid U A B t) atTop (𝓝 0) ∧ Tendsto (pairGrid U B A t) atTop (𝓝 0) := by
  have he (s : ℝ) :
      Tendsto (fun n => ⟪U t (pulse A n)-U 0 (pulse A n),U s (pulse B n)⟫) atTop (𝓝 0) := by
    have hc := (h t ht).mul_const (Real.sqrt M)
    rw [zero_mul] at hc
    refine squeeze_zero_norm' (Eventually.of_forall fun n => ?_) hc
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [LinearIsometry.norm_map]
    exact Real.le_sqrt_of_sq_le (pulse_norm hb _)
  constructor
  · unfold pairGrid
    simpa only [inner_sub_left,LinearIsometry.inner_map_map,ho,sub_zero] using he 0
  · have hn := (he t).neg
    rw [neg_zero] at hn
    refine hn.congr' (Eventually.of_forall fun n => ?_)
    rw [inner_sub_left,LinearIsometry.inner_map_map,ho,zero_sub,neg_neg,pairGrid,real_inner_comm]

end Kpz.ModeExclusion
