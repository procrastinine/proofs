import Kpz.ModeExclusion.Lag

/-!
# A finite sum of observations and its projection

At a fixed number of times, test the sum of the observations against
the sum of their weak limits. This gives a lower bound without choosing a
weakly convergent subsequence of the observations.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


open scoped RealInnerProductSpace

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section norm

variable {A : ℕ → H} {f : ℕ → ℝ}

lemma lag_sum (hf : ∀ i j, ⟪A (i+(j+1)),A i⟫ = f j) (m : ℕ) :
    ⟪∑ i ∈ range (m+1), A i, A (m+1)⟫ = ∑ j ∈ range (m+1), f j := by
  rw [sum_inner,← sum_range_reflect f]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [real_inner_comm,← hf i]
  congr 2
  omega

lemma weighted_step (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range (m+1), ((m+1-j:ℕ):ℝ) * f j =
      (∑ j ∈ range m, ((m-j:ℕ):ℝ) * f j) + ∑ j ∈ range (m+1), f j := by
  rw [sum_range_succ,sum_range_succ f,← add_assoc,← sum_add_distrib]
  simp only [Nat.add_sub_cancel_left,Nat.cast_one,one_mul,add_left_inj]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [show m+1-j = (m-j)+1 by omega,Nat.cast_succ,add_mul,one_mul]

lemma norm_lags (hf : ∀ i j, ⟪A (i+(j+1)),A i⟫ = f j) (m : ℕ) :
    ‖∑ i ∈ range (m+1), A i‖^2 =
      (∑ i ∈ range (m+1), ‖A i‖^2) + 2 * (m+1:ℝ) * total m f := by
  have hw (k : ℕ) : 2 * (k+1:ℝ) * total k f =
      2 * ∑ j ∈ range k, ((k-j:ℕ):ℝ) * f j := by
    rw [mul_assoc,total,mul_sum (range k)]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [tent]
    field_simp
  rw [hw]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ A,norm_add_sq_real,lag_sum hf,ih,
      sum_range_succ (fun i => ‖A i‖^2) (m+1),weighted_step f]
    ring

lemma norm_lags_le (hf : ∀ i j, ⟪A (i+(j+1)),A i⟫ = f j)
    {M : ℝ} (hb : ∀ i, ‖A i‖^2 ≤ M) (m : ℕ) :
    ‖∑ i ∈ range (m+1), A i‖^2 ≤ (m+1:ℝ)*M + 2 * (m+1:ℝ) * total m f := by
  rw [norm_lags hf]
  gcongr
  simpa [nsmul_eq_mul] using sum_le_sum (s:=range (m+1))
    (f:=fun i => ‖A i‖^2) (g:=fun _ => M) (fun i _ => hb i)

lemma norm_lags_ge (hf : ∀ i j, ⟪A (i+(j+1)),A i⟫ = f j)
    {b : ℝ} (hb : ∀ j : ℕ, b*(1/((j:ℝ)+1)) ≤ f j) (m : ℕ) :
    2 * (m+1:ℝ) * (b*scale m) ≤ ‖∑ i ∈ range (m+1), A i‖^2 := by
  rw [norm_lags hf]
  refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [scale,total,total,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hb j) (tent_nonneg _ _)

end norm

/-- To transfer the lower bound it suffices to test each time against
the images of the transported packets. -/
def Projects (A : ℕ → ℕ → H) (J : ℕ → E →ₗᵢ[ℝ] H) (L : ℕ → E) : Prop :=
  ∀ i j, Tendsto (fun t => ⟪A t i,J t (L j)⟫) atTop (𝓝 ⟪L i,L j⟫)

variable {A : ℕ → ℕ → H} {J : ℕ → E →ₗᵢ[ℝ] H} {L : ℕ → E}

theorem Projects.norm_lower (h : Projects A J L) (m : ℕ) :
    ∀ᶠ t in atTop, ‖∑ i ∈ range (m+1), L i‖^2 - 1 ≤ ‖∑ i ∈ range (m+1), A t i‖^2 := by
  let y := ∑ i ∈ range (m+1), L i
  have hw : Tendsto (fun t => ⟪∑ i ∈ range (m+1), A t i,J t y⟫)
      atTop (𝓝 (‖y‖^2)) := by
    rw [← real_inner_self_eq_norm_sq]
    unfold y
    simp only [map_sum,sum_inner,inner_sum]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => h j i
  filter_upwards [eventually_gt_atTop (0:ℕ),
    hw.eventually (lt_mem_nhds (show ‖y‖^2 - 1/2 < ‖y‖^2 by linarith))] with t ht htw
  have ht' := norm_sub_sq_real (∑ i ∈ range (m+1), A t i) (J t y)
  have hn : ‖J t y‖^2 = ‖y‖^2 := by rw [(J t).norm_map]
  change ‖y‖^2 - 1 ≤ _
  linarith [sq_nonneg ‖(∑ i ∈ range (m+1), A t i)-J t y‖]

theorem Projects.lag_lower (h : Projects A J L)
    {M b : ℝ} {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (hA : ∀ t : ℕ, 0 < t → ∀ i, ‖A t i‖^2 ≤ M)
    (hf : ∀ t : ℕ, 0 < t → ∀ i j, ⟪A t (i+(j+1)),A t i⟫ = f t j)
    (hg : ∀ i j, ⟪L (i+(j+1)),L i⟫ = g j)
    (hb : ∀ j : ℕ, b*(1/((j:ℝ)+1)) ≤ g j) (m : ℕ) :
    ∀ᶠ t in atTop, b*scale m - (M+1)/2 ≤ total m (f t) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),h.norm_lower m] with t ht hl
  have h₁ := norm_lags_le (hf t ht) (hA t ht) m
  have h₂ := norm_lags_ge hg hb m
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*((m:ℝ)+1))
  linarith [(Nat.cast_nonneg (α:=ℝ) m)]

end Kpz.ModeExclusion
