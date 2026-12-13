module

public import Quench.Matrices.SquareInterpolation

/-!
# Iteration at a contracting field

A fixed power in the length comparison may be very large. Since
the field contracts at each step, one application of the small-field
estimate absorbs this power, uniformly over the starting size.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Heat.Laplace

open Real
variable {K L : ℕ} {U : ℝ}

theorem iterate (P : ℕ → ℝ → ℝ) (hu : 0 < U) (hL : 0 < L)
    (base : ∀ n, 0 < n → P n 0 ≤ U)
    (continuous : ∀ n, 0 < n → ContinuousAt (P n) 0)
    (small : ∀ n, 0 < n → ∀ s t D : ℝ, |t| ≤ s/2 → P n s ≤ D → P n (-s) ≤ D →
      P n t ≤ P n 0 + |t| * (1 + (D+D)))
    (step : ∀ n, 0 < n → K ≤ n → ∀ s : ℝ, ∃ j : ℕ, 0 < j ∧ j < n ∧
      ∃ t : ℝ, |t| ≤ |s|/2 ∧ (P j t ≤ U+1 → P n s ≤ (U+1)^L)) :
    ∃ s D : ℝ, 0 < s ∧ 0 < D ∧ ∀ n, 0 < n → P n s ≤ D ∧ P n (-s) ≤ D := by
  let D := (U+1)^L
  have hD : U < D := lt_of_lt_of_le (by linarith : U < U+1)
    (le_self_pow₀ (by linarith : 1 ≤ U+1) hL.ne')
  have hd := hu.trans hD
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ n ∈ range K, 0 < n → P n s ≤ D ∧ P n (-s) ≤ D := by
    rw [Finset.eventually_all]
    intro n _
    by_cases hn : 0 < n
    · have ht := (continuous n hn).tendsto
      have ht' : Tendsto (fun s => P n (-s)) (𝓝 (0:ℝ)) (𝓝 (P n 0)) :=
        ht.comp (by simpa using (tendsto_id (x := 𝓝 (0:ℝ))).neg)
      have he := gt_mem_nhds ((base n hn).trans_lt hD)
      exact ((ht.eventually he).and (ht'.eventually he)).filter_mono
        nhdsWithin_le_nhds |>.mono fun _ h _ => ⟨h.1.le,h.2.le⟩
    simp [hn]
  have hbound : ∀ᶠ s : ℝ in 𝓝[>] 0, s < 1/(1+(D+D)) :=
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/(1+(D+D))) : ∀ᶠ s : ℝ in 𝓝 0, _).filter_mono
      nhdsWithin_le_nhds
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hs,h₀,h₁⟩ := (hp.and (hsmall.and hbound)).exists
  change 0 < s at hs
  rw [lt_div_iff₀ (by positivity)] at h₁
  refine ⟨s,D,hs,hd,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases lt_or_ge n K with hk|hk
    · exact h₀ n (mem_range.mpr hk) hn
    have ha (r : ℝ) (hr : |r| = s) : P n r ≤ D := by
      obtain ⟨j,hj,hjn,t,ht,he⟩ := step n hn hk r
      rw [hr] at ht
      obtain ⟨hp,hm⟩ := ih j hjn hj
      exact he ((small j hj s t D ht hp hm).trans (add_le_add (base j hj)
        ((mul_le_mul_of_nonneg_right (by linarith : |t| ≤ s) (by positivity)).trans h₁.le)))
    exact ⟨ha _ (abs_of_pos hs),ha _ (by rw [abs_neg,abs_of_pos hs])⟩

end Quench.Heat.Laplace
end
