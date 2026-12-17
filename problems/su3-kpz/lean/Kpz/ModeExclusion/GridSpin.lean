import Kpz.ModeExclusion.Plateau

/-!
# A signed spin profile controls the sum of squared correlations

For a convolution with an expanding spatial scale, the largest
covariance over all positions tends to zero. Compact support at
time zero bounds the sum of the absolute covariances on the grid.
These two facts together control the negative square term in the
fourth cumulant, uniformly in the size of the averaging window.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A B : ℝ → H} {U : ℝ → H →ₗᵢ[ℝ] H} {r M : ℝ}

open scoped ENNReal

variable {C : Kernel} {f D : ℝ → ℝ}

lemma BoundedSpin.bounded_integral (hr : BoundedSpin C 1 M)
    (hf : Integrable f) (x d : ℝ) :
    Integrable (fun y => f y * C 0 (x-d*y)) := by
  refine (hf.norm.mul_const M).mono' (hf.aestronglyMeasurable.mul
    (((hr.measured _ le_rfl).comp (show Measurable (fun y => x-d*y) by fun_prop)).aestronglyMeasurable))
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact hr.bound _ le_rfl _) (norm_nonneg _)

lemma SpinScale.uniform (h : SpinScale C f D) (hr : BoundedSpin C 1 M)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in atTop, ∀ x, |C t x| ≤ ε := by
  have hf := h.finite.mul_const M
  obtain ⟨δ,hδ,hδ'⟩ := exists_pos_setLIntegral_lt_of_measure_lt
    hf.hasFiniteIntegral.ne (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨η,_,hη,hη'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
  have hp := ENNReal.ofReal_pos.mp hη
  have hlim : Tendsto (fun t => 2 / D t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop h.grows
  filter_upwards [eventually_gt_atTop 0,h.grows.eventually (eventually_gt_atTop 0),
    hlim.eventually (gt_mem_nhds hp)] with t ht hd he x
  let s := Set.Icc ((x-1)/D t) ((x+1)/D t)
  have hs : volume s < δ := by
    rw [Real.volume_Icc,← sub_div,show x+1-(x-1)=2 by ring]
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal he.le) hη'
  have hz (y : ℝ) (hy : y ∉ s) : f y * C 0 (x-D t*y) = 0 := by
    rw [hr.outside,mul_zero]
    by_contra! hh
    obtain ⟨a,b⟩ := abs_lt.mp hh
    exact hy ⟨(div_le_iff₀ hd).mpr (by linarith),(le_div_iff₀ hd).mpr (by linarith)⟩
  rw [h.covariance _ ht,← setIntegral_eq_integral_of_forall_compl_eq_zero hz,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (hr.bounded_integral h.finite x (D t)).norm.integrableOn
      hf.norm.integrableOn (fun y => ?_)).trans ?_)
  · rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left
      (by rw [Real.norm_eq_abs]; exact (hr.bound _ le_rfl _).trans (le_abs_self _)) (norm_nonneg _)
  · rw [integral_norm_eq_lintegral_eNorm hf.integrableOn.aestronglyMeasurable]
    exact le_of_lt ((ENNReal.lt_ofReal_iff_toReal_lt hf.integrableOn.hasFiniteIntegral.ne).mp (hδ' s hs))

lemma BoundedSpin.grid_mass (hr : BoundedSpin C 1 M) (x : ℝ) (N : ℕ) :
    ∑ j ∈ range N, |C 0 (x-j)| ≤ 3*M := by
  let s := (range N).filter fun j : ℕ => |x-j| < 1
  have he : ∑ j ∈ range N, |C 0 (x-j)| = ∑ j ∈ s, |C 0 (x-j)| := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro j hj hj'
    have h : 1 ≤ |x-j| := not_lt.mp fun h => hj' (mem_filter.mpr ⟨hj,h⟩)
    rw [hr.outside _ h,abs_zero]
  have hcard : s.card ≤ 3 := by
    rcases s.eq_empty_or_nonempty with h | ⟨j,hj⟩
    · simp [h]
    have hs : s ⊆ Icc (j-1) (j+1) := by
      intro k hk
      obtain ⟨a,b⟩ := abs_lt.mp (mem_filter.mp hj).2
      obtain ⟨c,d⟩ := abs_lt.mp (mem_filter.mp hk).2
      have ha : k < j+2 := by exact_mod_cast (show (k:ℝ) < j+2 by linarith)
      have hb : j < k+2 := by exact_mod_cast (show (j:ℝ) < k+2 by linarith)
      rw [mem_Icc]
      omega
    exact (card_le_card hs).trans (by rw [Nat.card_Icc]; omega)
  rw [he]
  have hm := (abs_nonneg _).trans (hr.bound _ le_rfl 0)
  refine (sum_le_sum (g:=fun _ => M) fun _ _ => hr.bound _ le_rfl _).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hm

lemma SpinScale.grid_mass (h : SpinScale C f D) (hr : BoundedSpin C 1 M)
    {t : ℝ} (ht : 0 < t) (x : ℝ) (N : ℕ) :
    ∑ j ∈ range N, |C t (x-j)| ≤ (∫ y, ‖f y‖) * (3*M) := by
  have hi (j : ℕ) := (hr.bounded_integral h.finite (x-j) (D t)).norm
  simp only [h.covariance _ ht,← Real.norm_eq_abs]
  refine (sum_le_sum (fun _ _ => norm_integral_le_integral_norm _)).trans ?_
  rw [← integral_finsetSum _ (fun j _ => hi j),← integral_mul_const]
  refine integral_mono (integrable_finsetSum _ (fun j _ => hi j)) (h.finite.norm.mul_const _) (fun y => ?_)
  simp only [norm_mul,← mul_sum,show ∀ j : ℕ, x-j-D t*y = x-D t*y-j by intro; ring]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [Real.norm_eq_abs] using hr.grid_mass (x-D t*y) N

theorem SpinScale.grid_vanish (h : SpinScale C f D) (hr : BoundedSpin C 1 M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ N, grid (fun x => C t x ^ 2) N ≤ ε := by
  let K := (∫ y, ‖f y‖) * (3*M)
  have hp : 0 < |K| + 1 := by positivity
  let η := ε / (|K|+1)
  have hη : 0 < η := div_pos hε hp
  filter_upwards [h.uniform hr hη,eventually_gt_atTop 0] with t ht h₀ N
  by_cases hn : N = 0
  · simpa [grid,hn] using hε.le
  have hN : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [grid,div_le_iff₀ hN,show ε*N = ∑ _i ∈ range N, ε by simp [nsmul_eq_mul,mul_comm]]
  refine sum_le_sum fun i _ => ?_
  have hK : ∑ j ∈ range N, |C t (i-j)| ≤ |K|+1 :=
    (h.grid_mass hr h₀ _ _).trans ((le_abs_self K).trans (by linarith))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hK hη.le).trans (by
    unfold η
    rw [div_mul_cancel₀ _ hp.ne']))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (ht _) (abs_nonneg _)

theorem Homogeneous.square_vanish (hh : Homogeneous U A A) (ha : WhiteBlock A 1 M)
    (h : SpinScale (correlation U A A) f D)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ N, squareGridAt U A t N ≤ ε := by
  filter_upwards [h.grid_vanish (ha.bounded U) hε,eventually_gt_atTop 0] with t ht h₀ N
  have e (x y : ℝ) : ⟪U t (A x),U 0 (A y)⟫ = correlation U A A t (x-y) := by
    simpa only [zero_add] using hh 0 t le_rfl h₀.le x y
  simpa only [squareGridAt,squareGrid,grid,e] using ht N

end Kpz.ModeExclusion
