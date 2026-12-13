module

public import Quench.Pairs.MeasuredPairs
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Tactic.GCongr

/-!
# Mixed correlations from a local replacement estimate

A conditional mean in one disjoint box is a vector in a normed space
with the supremum norm over the exterior data. Averaging the product
over those data is a multilinear form of norm at most one.

The number of insertions is arbitrary. The spaces for the conditional
means and their coupling may change with the lattice.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Scales

namespace Boxes

variable {ι : Type*} [Fintype ι]

def cost (ι : Type*) [Fintype ι] (C : ℝ) :=
  (Fintype.card ι : ℝ) * C ^ (Fintype.card ι - 1)

theorem compare {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (F : ContinuousMultilinearMap ℝ E ℝ) (hf : ‖F‖ ≤ 1)
    (X Y : ∀ i, E i) (hX : ∀ i, ‖X i‖ ≤ C) (hY : ∀ i, ‖Y i‖ ≤ C)
    (he : ∀ i, ‖X i - Y i‖ ≤ ε) :
    |F X - F Y| ≤ cost ι C * ε := by
  have ha : max ‖X‖ ‖Y‖ ≤ C :=
    max_le ((pi_norm_le_iff_of_nonneg hC).mpr hX) ((pi_norm_le_iff_of_nonneg hC).mpr hY)
  have hb : ‖X-Y‖ ≤ ε := (pi_norm_le_iff_of_nonneg hε).mpr he
  rw [← Real.norm_eq_abs]
  apply (F.norm_image_sub_le X Y).trans
  unfold cost
  have h₁ : 0 ≤ max ‖X‖ ‖Y‖ := le_max_of_le_left (norm_nonneg X)
  calc
    _ ≤ 1 * (Fintype.card ι : ℝ) * C ^ (Fintype.card ι - 1) * ε := by gcongr
    _ = _ := by rw [one_mul]

/-- Two disjoint boxes convert the one-box estimate into a relative
error for the spin covariance. This is the replacement input in
the raw measurement theorem. -/
theorem covariance {E : Fin 2 → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] {C ε a c : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (ha : 0 < a) (hc : 0 < c) (F : ContinuousMultilinearMap ℝ E ℝ) (hf : ‖F‖ ≤ 1)
    (pair bond : ∀ i, E i) (hB : F bond = a^2)
    (hX : ∀ i, ‖pair i‖ ≤ C*(a*c)) (hY : ∀ i, ‖bond i‖ ≤ C*a)
    (he : ∀ i, ‖pair i - c • bond i‖ ≤ ε*(a*c)) :
    |F pair / (a*c)^2 - 1| ≤ 2*C*ε := by
  have hy (i) : ‖c • bond i‖ ≤ C*(a*c) := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    exact (mul_le_mul_of_nonneg_left (hY i) hc.le).trans (by apply le_of_eq; ring)
  have hb : F (fun i ↦ c • bond i) = (a*c)^2 := by
    rw [F.map_smul_univ (fun _ ↦ c) bond, hB, smul_eq_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    ring
  have h := compare (by positivity) (by positivity) F hf pair _ hX hy he
  rw [hb] at h
  norm_num [cost] at h
  rw [div_sub_one (by positivity), abs_div, abs_of_pos (by positivity : 0 < (a*c)^2),
      div_le_iff₀ (by positivity)]
  exact h.trans (by apply le_of_eq; ring)

/-- Every joint limit is fixed by the limits of words with only spin
marks. The same error estimate holds after taking the lattice limit. -/
theorem hierarchy {N : Type*} {l : Filter N} [l.NeBot]
    {E : N → ι → Type*} [∀ n i, SeminormedAddCommGroup (E n i)]
    [∀ n i, NormedSpace ℝ (E n i)] (F : ∀ n, ContinuousMultilinearMap ℝ (E n) ℝ)
    (X : ∀ n i, E n i) (Y : ℝ → ∀ n i, E n i)
    {C d₀ : ℝ} {ε shape : ℝ → ℝ} (hC : 0 ≤ C) (he : Tendsto ε atTop (𝓝 0))
    (hpos : ∀ d, d₀ < d → 0 ≤ ε d)
    (h : ∀ d, d₀ < d → ∀ᶠ n in l, ‖F n‖ ≤ 1 ∧
      (∀ i, ‖X n i‖ ≤ C) ∧ (∀ i, ‖Y d n i‖ ≤ C) ∧
      ∀ i, ‖X n i - Y d n i‖ ≤ ε d)
    (converges : ∀ d, d₀ < d → Tendsto (fun n ↦ F n (Y d n)) l (𝓝 (shape d))) :
    ∃ a, Tendsto (fun n ↦ F n (X n)) l (𝓝 a) ∧ Tendsto shape atTop (𝓝 a) ∧
      ∀ d, d₀ < d → |a - shape d| ≤ cost ι C * ε d := by
  have he' : Tendsto (fun d ↦ cost ι C * ε d) atTop (𝓝 0) := by
    simpa using he.const_mul (cost ι C)
  have close (d : ℝ) (hd : d₀ < d) :
      ∀ᶠ n in l, |F n (X n) - F n (Y d n)| ≤ cost ι C * ε d := by
    filter_upwards [h d hd] with n hn
    exact compare hC (hpos d hd) _ hn.1 _ _ hn.2.1 hn.2.2.1 hn.2.2.2
  obtain ⟨a, ha⟩ : ∃ a, Tendsto (fun n ↦ F n (X n)) l (𝓝 a) := by
    apply limit_of_approximation
    intro δ hδ
    obtain ⟨d, hd, hle⟩ := ((eventually_gt_atTop d₀).and (he'.eventually_le_const hδ)).exists
    exact ⟨_,_,converges d hd, (close d hd).mono fun _ hn ↦ hn.trans hle⟩
  have hb (d) (hd : d₀ < d) : |a - shape d| ≤ cost ι C * ε d :=
    le_of_tendsto ((ha.sub (converges d hd)).abs) (close d hd)
  refine ⟨a,ha,?_,hb⟩
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [eventually_gt_atTop d₀, he'.eventually (gt_mem_nhds hδ)] with d hd hlt
  rw [dist_comm,Real.dist_eq]
  exact (hb d hd).trans_lt hlt

end Boxes

end Quench.Scales
end
