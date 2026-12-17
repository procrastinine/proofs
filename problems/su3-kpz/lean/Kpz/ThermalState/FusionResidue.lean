import Kpz.ThermalState.FusionRadii

/-!
# The polynomial in the pole radius is determined off the imaginary axis
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


def rim (k : ℤ) (x : ℝ) := (x:ℂ) + Complex.I * ((k:ℝ)/2:ℝ)

lemma rim_re (k : ℤ) (x : ℝ) : (rim k x).re = x := by simp [rim]

lemma rim_limit (h : ℝ) :
    Tendsto (fun u : ℝ => (u:ℂ) * phaseDerivative u h) (𝓝[>] (0:ℝ))
      (𝓝 (if h = 0 then Complex.I else 0)) := by
  by_cases hh : h = 0
  · subst h
    rw [ite_eq_left rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hn : (u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hu)
    simp [phaseDerivative,mul_div_cancel₀ _ hn]
  rw [ite_eq_right hh]
  have ht : Tendsto (fun u : ℝ => (u:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt
      (x:=(0:ℝ)) (s:=Set.Ioi 0)).tendsto
  simpa only [phaseDerivative,Pi.div_apply,zero_mul] using ht.mul ((tendsto_const_nhds
    (x:=Complex.I)).div (ht.add_const (Complex.I*h)) (by simp [hh]))

lemma pair_limit {j k : ℤ} (hj : 0 < j) (hk : 0 ≤ k) :
    Tendsto (fun x : ℝ => (x:ℂ)*pairPhase ((k:ℝ)/2) (rim j x)) (𝓝[>] (0:ℝ))
      (𝓝 (if k = j then -Complex.I else 0)) := by
  have h₁ : (j:ℝ)/2 + (k:ℝ)/2 ≠ 0 := by positivity
  have h₂ : ((j:ℝ)/2 - (k:ℝ)/2 = 0) ↔ k = j := by
    rw [sub_eq_zero,div_left_inj₀ (show (2:ℝ) ≠ 0 by norm_num),Int.cast_inj,eq_comm]
  have ht := (rim_limit ((j:ℝ)/2 + (k:ℝ)/2)).sub
    (rim_limit ((j:ℝ)/2 - (k:ℝ)/2))
  rw [ite_eq_right h₁,if_congr h₂ rfl rfl,zero_sub,apply_ite Neg.neg,neg_zero] at ht
  refine ht.congr fun x => ?_
  unfold pairPhase phaseDerivative rim
  push_cast
  ring_nf

lemma read_limit {x : Atoms} (hx : Supported x 0) {j : ℤ} (hj : 0 < j) :
    Tendsto (fun u : ℝ => (u:ℂ)*read (rim j u) x) (𝓝[>] (0:ℝ))
      (𝓝 (x j * (-Complex.I))) := by
  have hh := tendsto_finsetSum x.support fun k hk =>
    (pair_limit hj (show 0 ≤ k by
      by_contra! ht; exact Finsupp.mem_support_iff.mp hk (hx _ ht))).const_mul (x k)
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq'] at hh
  rw [ite_eq_left_iff.mpr (fun he => by
    have ht := Finsupp.notMem_support_iff.mp he
    rw [ht,zero_mul])] at hh
  refine hh.congr fun u => ?_
  rw [read_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

theorem read_injective {x y : Atoms} (hx : Supported x 0) (hy : Supported y 0)
    (h₀ : x 0 = y 0) (he : ∀ z : ℂ, z.re ≠ 0 → read z x = read z y) :
    x = y := by
  apply Finsupp.ext
  intro j
  rcases lt_trichotomy j 0 with hj|hj|hj
  · rw [hx _ hj,hy _ hj]
  · rw [hj,h₀]
  have hr := (read_limit hx hj).congr' (show
      (fun u : ℝ => (u:ℂ)*read (rim j u) x) =ᶠ[𝓝[>] (0:ℝ)]
      (fun u : ℝ => (u:ℂ)*read (rim j u) y) from by
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [he _ (by rw [rim_re]; exact ne_of_gt hu)])
  exact mul_right_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero)
    (tendsto_nhds_unique hr (read_limit hy hj))

end Kpz.ThermalState.Fusion
