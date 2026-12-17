import Kpz.ModeExclusion.Drifts

/-!
# Correlations at integer time lags

A sum at m+1 consecutive times gives weight 1−j/(m+1) to lag j.
These weights retain the logarithmic divergence of the harmonic
series. Contributions small compared with 1/j cannot produce that
divergence with a positive coefficient.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


/-- The index j corresponds to time lag j+1. -/
def tent (m j : ℕ) : ℝ := ((m-j:ℕ):ℝ) / (m+1:ℝ)

def total (m : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range m, tent m j * f j

def scale (m : ℕ) : ℝ := total m (fun j => 1 / ((j:ℝ)+1))

lemma tent_nonneg (m j : ℕ) : 0 ≤ tent m j := by unfold tent; positivity

lemma tent_le (m j : ℕ) : tent m j ≤ 1 := by
  rw [tent,div_le_one (by positivity)]
  exact (Nat.cast_le.mpr (Nat.sub_le m j)).trans (by simp)

lemma total_mono {f g : ℕ → ℝ} (m : ℕ) (h : ∀ j ∈ range m, f j ≤ g j) :
    total m f ≤ total m g :=
  sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h j hj) (tent_nonneg m j)

lemma scale_eq (m : ℕ) : scale m = (harmonic m : ℝ) - m/(m+1:ℝ) := by
  have e : (m:ℝ)/(m+1:ℝ) = ∑ _j ∈ range m, 1/((m:ℝ)+1) := by
    rw [sum_const,card_range,nsmul_eq_mul]
    ring
  rw [scale,total,e,harmonic,Rat.cast_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [tent,Nat.cast_sub (mem_range.mp hj).le,Rat.cast_inv,Rat.cast_natCast,
    Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem scale_grows : Tendsto scale atTop atTop := by
  have ht := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (b+1))] with m hm
  rw [scale_eq]
  have h : b+1 ≤ (harmonic m : ℝ) := hm.trans (log_add_one_le_harmonic m)
  have he : (m:ℝ)/(m+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  linarith

lemma total_small {f : ℕ → ℝ} (hn : ∀ j, 0 ≤ f j) {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ᶠ j in atTop, f j ≤ ε * (1/((j:ℝ)+1))) :
    ∃ C : ℝ, ∀ m, total m f ≤ C + ε * scale m := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hf
  refine ⟨∑ j ∈ range N, f j,fun m => ?_⟩
  have e : ∑ j ∈ range m, (if j < N then f j else 0) ≤ ∑ j ∈ range N, f j := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg
      (fun j hj => mem_range.mpr (mem_filter.mp hj).2) (fun j _ _ => hn j)
  refine le_trans ?_ (add_le_add e le_rfl)
  rw [scale,total,total,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm ε]
  split
  · exact (mul_le_of_le_one_left (hn j) (tent_le m j)).trans
      (le_add_of_nonneg_right (mul_nonneg (tent_nonneg _ _) (by positivity)))
  · rename_i h
    rw [zero_add]
    exact mul_le_mul_of_nonneg_left (hN j (le_of_not_gt h)) (tent_nonneg _ _)

theorem no_harmonic_mass {f : ℕ → ℝ} (hn : ∀ j, 0 ≤ f j)
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, f j ≤ ε * (1/((j:ℝ)+1)))
    {b C : ℝ} (hb : 0 < b) (hl : ∀ m, b * scale m - C ≤ total m f) : False := by
  obtain ⟨D,hd⟩ := total_small hn (half_pos hb) (hf _ (half_pos hb))
  obtain ⟨m,hm⟩ := (scale_grows.eventually (eventually_gt_atTop ((C+D)/(b/2)))).exists
  have h := (div_lt_iff₀ (half_pos hb)).mp hm
  linarith [hl m,hd m]

/-- The interval used in the velocity test may be replaced by
any set of positive Lebesgue measure. -/
theorem no_harmonic_drifts {ι : Type*} [Countable ι] {w a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hs : Summable a) {S : Set ℝ} (hS : volume S ≠ 0)
    (h : ∀ v ∈ S, ∃ b C : ℝ, 0 < b ∧ ∀ m, b * scale m - C ≤ total m (near w a v)) :
    False := by
  apply hS
  refine measure_mono_null ?_ (ae_iff.mp (drift_density w ha hs))
  intro v hv hv'
  obtain ⟨b,C,hb,hl⟩ := h v hv
  exact no_harmonic_mass (near_nonnegative ha v) hv' hb hl

end Kpz.ModeExclusion
