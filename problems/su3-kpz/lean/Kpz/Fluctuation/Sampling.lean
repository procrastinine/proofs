import Kpz.Fluctuation.Averaging

/-!
# Choosing a fixed label in an integral

Given a bounded sequence with converging overlaps against the
integrand, a single label suffices to match its overlap with the
average from below up to a constant error. Choosing the label
after taking the scalar limit keeps it independent of system size.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open MeasureTheory

variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
  {F : ℕ → ι → Hs d} {X Y : ℕ → Hs d} {w : ι → ℝ}

namespace Dominated

variable (h : Dominated μ F w)

include h

lemma select (hb : ∃ C, ∀ N, ‖X N‖ ≤ C)
    (hp : ∀ᵐ z ∂μ, Paired X (fun N => F N z)) :
    ∃ Z, Strong Z ∧ (∀ N, ‖Z N‖ ≤ ∫ z, w z ∂μ) ∧
      ∀ᶠ N in atTop, ⟪X N, average μ F N - Z N⟫_ℝ < 1 := by
  let M := ∫ z, w z ∂μ
  have hM : 0 ≤ M := (norm_nonneg _).trans (h.norm_bound 0)
  by_cases he : M = 0
  · refine ⟨_,strong_zero,fun N => by rw [norm_zero]; exact hM,?_⟩
    refine .of_forall fun N => ?_
    have hz := norm_eq_zero.mp ((h.norm_bound N).trans_eq he |>.antisymm (norm_nonneg _))
    simp [hz]
  have hm := lt_of_le_of_ne hM (Ne.symm he)
  obtain ⟨g,hg,ht,ha⟩ := h.tested hb hp
  let A := ∫ z, g z ∂μ
  have hx : ∃ z, Strong (fun N => F N z) ∧ (∀ N, ‖F N z‖ ≤ w z) ∧
      Tendsto (fun N => ⟪X N,F N z⟫_ℝ) atTop (𝓝 (g z)) ∧
      (A-1)*w z < M*g z := by
    by_contra! hf
    have hle : (∫ z, M*g z ∂μ) ≤ ∫ z, (A-1)*w z ∂μ := by
      refine integral_mono_ae (hg.const_mul M) (h.weight.const_mul _) ?_
      filter_upwards [h.converges,ae_all_iff.mpr h.bound,ht] with z hz h₁ h₂
      exact hf z hz h₁ h₂
    rw [integral_const_mul,integral_const_mul] at hle
    change M*A ≤ (A-1)*M at hle
    nlinarith
  obtain ⟨z,hz,hn,hl,hi⟩ := hx
  have hw : 0 < w z := by
    refine lt_of_le_of_ne ((norm_nonneg _).trans (hn 0)) ?_
    intro e
    have hf (N) : F N z = 0 := norm_le_zero_iff.mp ((hn N).trans_eq e.symm)
    simp only [hf,inner_zero_right] at hl
    have : g z = 0 := tendsto_nhds_unique hl tendsto_const_nhds
    simp [← e,this] at hi
  refine ⟨_,hz.real_smul (M/w z),fun N => ?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hm hw)]
    exact (mul_le_mul_of_nonneg_left (hn N) (by positivity : 0 ≤ M/w z)).trans_eq
      (div_mul_cancel₀ _ hw.ne')
  · have h₁ : A - M/w z*g z < 1 := by
      have h₂ : A-1 < M/w z*g z := by
        rw [div_mul_eq_mul_div,lt_div_iff₀ hw]
        exact hi
      linarith
    simp only [inner_sub_right,real_inner_smul_right]
    exact (ha.sub (hl.const_mul _)).eventually (gt_mem_nhds h₁)

lemma residual (hy : Strong Y) (b : ℝ) :
    ∃ Z, Strong Z ∧ (∀ N, ‖Z N‖ ≤ ∫ z, w z ∂μ) ∧ ∀ᶠ N in atTop,
      ⟪b • average μ F N - Y N, average μ F N - Z N⟫_ℝ < 1 := by
  refine h.select ?_ ?_
  · obtain ⟨C,hC⟩ := hy.bounded
    refine ⟨‖b‖ * (∫ z, w z ∂μ) + C,fun N => (norm_sub_le _ _).trans
      (add_le_add ?_ (hC N))⟩
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (h.norm_bound N) (norm_nonneg _)
  · filter_upwards [h.converges] with z hz
    obtain ⟨a,ha⟩ := (h.weak hz).symm
    obtain ⟨c,hc⟩ := hy.paired hz
    simp only [Paired,inner_sub_left,real_inner_smul_left]
    exact ⟨_,(ha.const_mul b).sub hc⟩

end Dominated


namespace Dominated

variable (h : Dominated μ F w)

include h

lemma empirical (m : ℕ) :
    ∃ Y, Strong Y ∧ ∀ᶠ N in atTop,
      ‖(m:ℝ) • average μ F N - Y N‖^2 ≤ (m:ℝ) * (2 + (2 * ∫ z, w z ∂μ)^2) := by
  induction m with
  | zero => exact ⟨_,strong_zero,.of_forall fun N => by simp⟩
  | succ m ih =>
    obtain ⟨Y,hy,h₁⟩ := ih
    obtain ⟨Z,hz,hn,h₂⟩ := h.residual hy m
    refine ⟨_,hy.add hz,?_⟩
    filter_upwards [h₁,h₂] with N hN he
    have hb : ‖average μ F N - Z N‖ ≤ 2 * ∫ z, w z ∂μ :=
      (norm_sub_le _ _).trans ((add_le_add (h.norm_bound N) (hn N)).trans_eq (two_mul _).symm)
    rw [Nat.cast_succ,add_smul,one_smul,add_sub_add_comm,norm_add_sq_real]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hb 2]

/-- A Bochner integral of strongly converging sequences is strongly
converging under a common integrable bound on the norm. -/
theorem strong : Strong (average μ F) := by
  refine Strong.close fun ε hε => ?_
  let C := 2 + (2 * ∫ z, w z ∂μ)^2
  obtain ⟨m,hm⟩ := exists_nat_gt (C/ε^2)
  have hp : 0 < (m:ℝ) := lt_trans (by unfold C; positivity) hm
  have hc := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hm
  obtain ⟨Y,hy,hY⟩ := h.empirical m
  refine ⟨_,hy.real_smul (m:ℝ)⁻¹,hY.mono fun N hN => ?_⟩
  rw [← inv_smul_smul₀ hp.ne' (average μ F N),← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp),inv_mul_lt_iff₀ hp]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,sq (m:ℝ),mul_assoc]
  exact hN.trans_lt (mul_lt_mul_of_pos_left hc hp)

end Dominated

end Kpz.Fluctuation
