module

public import Monitored.Mixing

/-!
# From fixed inner events to the complete microscopic output law
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Clock

open Filter Topology

namespace Mixing

namespace View

variable (U : View)

theorem mean_dist (c : ℝ) : dist U.mean c ≤ U.variation c := by
  rw [Real.dist_eq]
  have h : U.mean - c = ∑ x, U.p x * (U.v x - c) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,U.mass,one_mul,mean]
  rw [h]
  exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => by
    rw [abs_mul,abs_of_nonneg (U.nonneg x)])

theorem move (a b : ℝ) :
    U.variation a ≤ U.variation b + dist b a := by
  calc
    _ ≤ ∑ x, U.p x * (|U.v x - b| + dist b a) := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (U.nonneg x)
      simpa only [Real.dist_eq] using dist_triangle (U.v x) b a
    _ = _ := by simp only [mul_add,sum_add_distrib,← sum_mul,U.mass,one_mul,variation]

/-- Conditional probabilities at a fixed intermediate square, on the same
outer partition space as the probabilities at the final square. -/
structure Approx where
  v : U.X → ℝ
  unit (x) : v x ∈ Set.Icc (0 : ℝ) 1

def Approx.view {U : View} (a : U.Approx) : View := { U with v := a.v, unit := a.unit }

def Approx.error {U : View} (a : U.Approx) := ∑ x, U.p x * |U.v x - a.v x|

theorem compare (a : U.Approx) (c : ℝ) :
    U.variation c ≤ a.error + a.view.variation c := by
  unfold Approx.error variation
  change _ ≤ _ + ∑ x, U.p x * |a.v x - c|
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [Real.dist_eq] using dist_triangle (U.v x) (a.v x) c) (U.nonneg x)

end View

variable {B : ℕ → View}

/-- A mark at an increasing radius is approximated, uniformly at all
sufficiently distant boundaries, by observations at fixed radii. -/
def Local (B : ℕ → View) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : ∀ R, (B R).Approx, Couples (fun R => (a R).view) ∧
    Extends (fun R => (a R).view) ∧ ∀ᶠ R in atTop, (a R).error ≤ ε

theorem Local.uniform (h : Local B) {ε : ℝ} (hε : 0 < ε) :
    ∃ c, ∀ᶠ R in atTop, (B R).variation c < ε := by
  obtain ⟨a,hc,he,ha⟩ := h (ε/2) (by positivity)
  obtain ⟨γ,_,hv⟩ := hc.limit he
  refine ⟨γ,?_⟩
  filter_upwards [ha,hv.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))] with R hab hvb
  change (a R).view.variation γ < ε/2 at hvb
  linarith only [hab,hvb,(B R).compare (a R) γ]

theorem Local.limit (h : Local B) :
    ∃ γ : ℝ, Tendsto (fun R => (B R).mean) atTop (𝓝 γ) ∧
      Tendsto (fun R => (B R).variation γ) atTop (𝓝 0) := by
  have hc : CauchySeq (fun R => (B R).mean) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨c,hc⟩ := h.uniform (show 0 < ε/2 by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.mp hc
    refine ⟨N,fun m hm n hn => ?_⟩
    have h1 := lt_of_le_of_lt ((B m).mean_dist c) (hN m hm)
    have h2 := lt_of_le_of_lt ((B n).mean_dist c) (hN n hn)
    exact lt_of_le_of_lt (dist_triangle_right _ _ c) (by linarith)
  obtain ⟨γ,hγ⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨γ,hγ,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨c,hc⟩ := h.uniform (show 0 < ε/3 by positivity)
  filter_upwards [hc,Metric.tendsto_nhds.mp hγ (ε/3) (by positivity)] with R h1 h2
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ((B R).variation_nonneg _)]
  have h3 := dist_triangle_left c γ (B R).mean
  linarith only [h1,h2,h3,(B R).mean_dist c,(B R).move γ c]

/-- For a finite alphabet of local outputs, obtain a probability distribution
and convergence in total variation of the joint law to the product with
the current boundary marginal. Apply to each conditional indicator on the
common boundary state space. -/
theorem product_limit {I : Type*} [Fintype I] (M : I → ℕ → View)
    (hloc : ∀ i, Local (M i)) (hprob : ∀ R, ∑ i, (M i R).mean = 1) :
    ∃ γ : I → ℝ, (∀ i, 0 ≤ γ i) ∧ (∑ i, γ i = 1) ∧
      (∀ i, Tendsto (fun R => (M i R).mean) atTop (𝓝 (γ i))) ∧
      Tendsto (fun R => ∑ i, (M i R).variation (γ i)) atTop (𝓝 0) := by
  choose γ hγ hv using fun i => (hloc i).limit
  refine ⟨γ,fun i => ?_,?_,hγ,?_⟩
  · apply ge_of_tendsto (hγ i)
    filter_upwards with R
    exact sum_nonneg fun x _ => mul_nonneg ((M i R).nonneg x) ((M i R).unit x).1
  · have hh := tendsto_finsetSum univ (fun i _ => hγ i)
    simp only [hprob] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  · simpa using tendsto_finsetSum univ fun i _ => hv i

end Mixing

end Monitored.Clock
