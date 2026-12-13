module

public import Quench.Potts.Marks.Spectrum
public import Quench.Potts.Rectangles.TorusComparison
public import Quench.Potts.Rectangles.TorusBand

/-!
# Uniform decay outside low-energy windows

A cubic approximation to the transfer eigenvalues controls a full
power at every fixed positive aspect ratio. This gives uniform smallness
on the complement of the low-energy spectrum, independently of the
dimension and without excluding zero transfer eigenvalues.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Calibrated

open Filter Topology Real Cubic

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {l : ℝ} {P : Bulk l}
  {ι : Type*} {v : Filter ι} {n k : ι → ℕ} {z ε : ℝ} (D : Calibrated C P)

include D

theorem base_approximation (hn : Tendsto n v atTop)
    (hk : Tendsto (fun i => (k i:ℝ)/n i) v (𝓝 z)) (hz : 0 < z) (hε : 0 < ε) :
    ∀ᶠ i in v, ∀ (S : RowSpectrum C (n i)) j,
      |S.base P j ^ k i - exp (-((k i:ℝ)/n i * S.scaled P j))| ≤ ε := by
  have h₀ := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  have h₁ : Tendsto (fun i => 1/(n i:ℝ)) v (𝓝 0) := tendsto_const_nhds.div_atTop h₀
  have h₂ : Tendsto (fun i => aspectError C (z/2) (z+1)/(n i:ℝ)^2) v (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (n := 2) (by decide)).comp h₀)
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    hk.eventually (lt_mem_nhds (show z/2 < z by linarith)),
    hk.eventually (gt_mem_nhds (show z < z+1 by linarith)),
    h₁.eventually (gt_mem_nhds (radius_pos 0)),h₂.eventually (gt_mem_nhds hε)]
    with i hi ha hb hr he
  have hn' : 0 < (n i:ℝ) := by positivity
  have hlow := (le_div_iff₀ hn').mp ha.le
  have hhigh := (div_le_iff₀ hn').mp hb.le
  have hp : 1 ≤ k i := by
    apply Nat.succ_le_of_lt
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < z/2*n i) hlow)
  intro S j
  rw [RowSpectrum.scaled,← mul_assoc,div_mul_cancel₀ _ hn'.ne']
  exact (D.bare_power (S.line j) hi hr.le hp).trans
    ((error_bound C (half_pos hz) hi hlow hhigh).trans he.le)

theorem base_decay (hn : Tendsto n v atTop)
    (hk : Tendsto (fun i => (k i:ℝ)/n i) v (𝓝 z)) (hz : 0 < z) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ᶠ i in v, ∀ (S : RowSpectrum C (n i)) j, R ≤ S.scaled P j →
      S.base P j ^ k i ≤ ε := by
  let R := max 0 (-(log (ε/2))/(z/2))
  refine ⟨R,?_⟩
  filter_upwards [D.base_approximation hn hk hz (half_pos hε),
    hk.eventually (lt_mem_nhds (show z/2 < z by linarith))] with i hi hl
  intro S j hj
  have hr : 0 ≤ R := le_max_left _ _
  have hr' := (div_le_iff₀ (half_pos hz)).mp (le_max_right 0 (-(log (ε/2))/(z/2)))
  have hx := mul_le_mul hj hl.le (half_pos hz).le (hr.trans hj)
  have hb : exp (-((k i:ℝ)/n i * S.scaled P j)) ≤ ε/2 := by
    rw [← Real.le_log_iff_exp_le (half_pos hε)]
    change -(log (ε/2)) ≤ R * (z/2) at hr'
    linarith
  linarith [(abs_le.mp (hi S j)).2]

theorem base_limit (hn : Tendsto n v atTop)
    (hk : Tendsto (fun i => (k i:ℝ)/n i) v (𝓝 z)) (hz : 0 < z)
    {S : ∀ i, RowSpectrum C (n i)} {j : ∀ i, Fin (n i) → C} {r : ℝ}
    (h : Tendsto (fun i => (S i).scaled P (j i)) v (𝓝 r)) :
    Tendsto (fun i => (S i).base P (j i) ^ k i) v (𝓝 (exp (-(z*r)))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [D.base_approximation hn hk hz (half_pos hε),
    Metric.tendsto_nhds.mp (hk.mul h).neg.rexp _ (half_pos hε)] with i hi h'
  have h₀ := hi (S i) (j i)
  rw [Real.dist_eq] at h' ⊢
  exact (abs_sub_le _ _ _).trans_lt (by linarith)

end Quench.Potts.Calibrated
