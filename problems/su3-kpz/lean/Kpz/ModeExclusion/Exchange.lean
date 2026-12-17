import Kpz.ModeExclusion.Exclusion

/-!
# The exchange normalization of the scalar test

For the exchange hierarchy only one nonzero pairing is needed.
The speed is 4b, so product measure in the real coordinate b
gives an absolutely continuous velocity law. The positive static
coefficient works at every rank 1 ≤ a < d and every block size.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}


def exchangeSpeed {Ξ : Type*} (z : Ξ × ℝ) : ℝ := 4 * z.2

lemma exchange_speed_ac {Ξ : Type*} [MeasurableSpace Ξ] (ρ : Measure Ξ)
    {κ : Measure (Ξ × ℝ)} (hκ : κ ≪ ρ.prod volume) :
    κ.map exchangeSpeed ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hz => ?_
  rw [Measure.map_apply (show Measurable exchangeSpeed by unfold exchangeSpeed; fun_prop) hs]
  apply hκ
  have he : volume ((fun b : ℝ => 4*b) ⁻¹' s) = 0 := by
    rw [Real.volume_preimage_mul_left (by norm_num : (4:ℝ) ≠ 0),hz,mul_zero]
  exact Measure.quasiMeasurePreserving_snd.preimage_null he

def exchangeOverlap (d a : ℕ) (r b c : ℝ) : ℝ :=
  4*c^2*((a:ℝ)*(d-a)) / ((d:ℝ)*(d^2-1)) *
    ∫ l in (0:ℝ)..r, (r-l)*Real.exp (-l*(b^2+c^2))

theorem exchangeOverlap_pos {d a : ℕ} (ha : 1 ≤ a) (had : a < d) {r : ℝ} (hr : 0 < r)
    (b : ℝ) {c : ℝ} (hc : 0 < c) :
    0 < exchangeOverlap d a r b c := by
  have hd : 1 < (d:ℝ) := by exact_mod_cast ha.trans_lt had
  have hd' : 0 < (d:ℝ)^2-1 := by nlinarith
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hda : 0 < (d:ℝ)-a := sub_pos.mpr (by exact_mod_cast had)
  refine mul_pos (by positivity) (intervalIntegral.integral_pos hr (by fun_prop) ?_ ?_)
  · exact fun l h => mul_nonneg (sub_nonneg.mpr h.2) (Real.exp_pos _).le
  · exact ⟨0,⟨le_rfl,hr.le⟩,mul_pos (by simpa) (Real.exp_pos _)⟩

theorem spinScale_of_power {C : Kernel} {f : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (ha' : a < 1)
    (hm : Measurable f) (hi : Integrable f) (hn : (∫ x, f x) = 1)
    (he : ∀ t, 0 < t → ∀ x, C t x = ∫ y, f y * C 0 (x-t^a*y)) :
    SpinScale C f (fun t => t^a) := by
  refine ⟨hm,hi,hn,tendsto_rpow_atTop ha,?_,he⟩
  refine (tendsto_rpow_neg_atTop (sub_pos.mpr ha')).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [neg_sub,Real.rpow_sub ht,Real.rpow_one]

variable {Ξ : Type*} [MeasurableSpace Ξ] {κ : Measure (Ξ × ℝ)} [SFinite κ]
    {J : ℕ → MarkSpace κ →ₗᵢ[ℝ] Lp ℝ 2 μ}
    {S : Submodule ℝ (Lp ℝ 2 κ)} {C : S → ℝ}
    {Z : Process Ω} {f : ℝ → ℝ}

/-- The physical assumptions are written with the two-thirds spatial
scale, speed 4b, complete and disjoint static intervals, and free
scalar covariances. The latter are tested on a dense span. -/
theorem exchange_excludes {d a : ℕ} (ha : 1 ≤ a) (had : a < d)
    (h : StationaryBlock μ Z r) (hr : 0 < r)
    (hm : Measurable f) (hi : Integrable f) (hn : (∫ x, f x) = 1)
    (he : ∀ t, 0 < t → ∀ x, spin μ Z t x = ∫ y, f y * spin μ Z 0 (x-t^(2/3:ℝ)*y))
    (ρ : Measure Ξ) (hκ : κ ≪ ρ.prod volume)
    (hd : Dense (S : Set (Lp ℝ 2 κ)))
    (hp : ∃ (φ : S) (b c : ℝ), 0 < c ∧ C φ = exchangeOverlap d a r b c)
    (h₁ : ∀ (n : ℕ), 0 < n → ∀ (x y : ℝ), n*y ≤ x → x+r ≤ n*(y+1) →
      ∀ φ : S, Real.sqrt n * ⟪h.static.triple.Q x,J n (fixed (φ:Lp ℝ 2 κ) y)⟫ = C φ)
    (h₂ : ∀ (n : ℕ), 0 < n → ∀ (x y : ℝ), x+r ≤ n*y ∨ n*(y+1) ≤ x →
      ∀ φ : S, ⟪h.static.triple.Q x,J n (fixed (φ:Lp ℝ 2 κ) y)⟫ = 0)
    (hf : FreeTransport h.evolution J exchangeSpeed S)
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {ι : Type*} [Countable ι] {Y : ι → Process Ω'} {α drift : ι → ℝ}
    (hα : Summable fun i => α i ^ 2)
    (hy : ∀ i, VariationalMode ν (Y i) (drift i) r) :
    ¬ IndependentSum ν Y α μ (change Z) := by
  obtain ⟨φ,b,c,hc,hφ⟩ := hp
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hp' : C φ ≠ 0 := by rw [hφ]; exact (exchangeOverlap_pos ha had hr' b hc).ne'
  have hs : LocalCovariance h.static.triple.Q r J S C := ⟨hd,⟨φ,hp'⟩,h₁,h₂⟩
  exact h.excludes_variational hr
    (spinScale_of_power (a:=2/3) (by norm_num) (by norm_num) hm hi hn he) hs
    (by unfold exchangeSpeed; fun_prop) (exchange_speed_ac ρ hκ) hf hα hy

end Kpz.ModeExclusion
