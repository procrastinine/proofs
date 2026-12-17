import Kpz.ModeExclusion.GroupResample

/-!
# Summing the covariances of moving groups

Relabel the final groups by any integer shift depending on time.
After that relabeling, the starting coordinate of group j, in
units of the group width, differs from j by at most one. This
allows ballistic motion at arbitrary speed. The distant groups
admit a summable majorant which is uniform in the number of
increments per group.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}


open Growth

/-- For a distant pair, realize the two groups by the variational
transition at unit time. It suffices to know their covariance. -/
def RemotePair (p : ℕ) (j : ℤ) (v : ℝ≥0) (C b : ℝ) : Prop :=
  ∃ (U V : Type) (_ : MeasurableSpace U) (_ : MeasurableSpace V)
    (P : Measure U) (Q : Measure V) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q)
    (x r : ℝ) (D : GroupSheet P Q p v x r C),
      1 ≤ r ∧ |x-r*j| ≤ r ∧ b = D.pair

lemma RemotePair.bound {p : ℕ} {j : ℤ} {v : ℝ≥0} {C b : ℝ} (h : RemotePair p j v C b)
    (hc : 0 ≤ C) (hj : 4 ≤ |(j:ℝ)|) :
    |b| ≤ (4^6 * (120 + 2*sheetCost v C)) * (1 / (j:ℝ)^6) := by
  obtain ⟨U,V,mU,mV,P,Q,hP,hQ,x,r,D,hr,hx,rfl⟩ := h
  have he : r * |(j:ℝ)| ≤ |x| + r := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ r), ← abs_mul,
      show r * (j:ℝ) = x - (x-r*j) by ring]
    exact (abs_sub _ _).trans (add_le_add le_rfl (hx.trans (le_abs_self _)))
  have h₁ : 2*r ≤ |x| := by nlinarith
  have h₂ : 2*(|(j:ℝ)|/4) ≤ |x| := by nlinarith
  have hg := D.remote h₁ h₂ hc (by linarith)
  rw [div_pow,Even.pow_abs (by decide : Even 6)] at hg
  have hp : 0 < (j:ℝ)^6 := by
    rw [← Even.pow_abs (by decide : Even 6)]
    positivity
  rw [← mul_div_assoc,mul_one,le_div_iff₀ hp]
  linarith

private def majorant (K : ℝ) (j : ℤ) :=
  if 4 ≤ |(j:ℝ)| then K * (1 / (j:ℝ)^6) else 1

private lemma far_offset {j : ℤ} (h : j ∉ Icc (-4) 4) : 4 ≤ |(j:ℝ)| := by
  rw [mem_Icc] at h
  rw [le_abs]
  have hw : 4 ≤ j ∨ 4 ≤ -j := by omega
  exact_mod_cast hw

private lemma majorant_sum (K : ℝ) : Summable (majorant K) := by
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_one_div_int_pow.mpr (by decide : 1 < 6)).mul_left |K|) ?_
  filter_upwards [Finset.eventually_cofinite_notMem (Icc (-4:ℤ) 4)] with j hj
  rw [majorant,ite_eq_left (far_offset hj),Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 1/(j:ℝ)^6)]

/-- Compact absolute continuity is imposed separately for each fixed
offset. The two path spaces can depend on this offset. -/
structure GroupLaw (p : ℕ → ℕ) (b : ℕ → ℤ → ℝ) : Prop where
  grows : Tendsto p atTop atTop
  localAC : ∀ j : ℤ, CompactGroups p (fun n => b n j)
  remote : ∃ (v : ℝ≥0) (C : ℝ), 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j : ℤ,
    4 ≤ |(j:ℝ)| → RemotePair (p n) j v C (b n j)

theorem GroupLaw.total {p : ℕ → ℕ} {b : ℕ → ℤ → ℝ} (h : GroupLaw p b) :
    (∀ᶠ n in atTop, Summable fun j => |b n j|) ∧
      Tendsto (fun n => ∑' j, |b n j|) atTop (𝓝 0) := by
  obtain ⟨v,C,hc,hr⟩ := h.remote
  let K := 4^6 * (120 + 2*sheetCost v C)
  have hv (j : ℤ) : Tendsto (fun n => |b n j|) atTop (𝓝 0) := by
    simpa only [abs_zero] using ((h.localAC j).vanish h.grows).abs
  have hsmall : ∀ᶠ n in atTop, ∀ j ∈ Icc (-4:ℤ) 4, |b n j| < 1 :=
    (eventually_all_finset _).mpr fun j _ => (hv j).eventually (gt_mem_nhds zero_lt_one)
  have hb : ∀ᶠ n in atTop, ∀ j, ‖|b n j|‖ ≤ majorant K j := by
    filter_upwards [hsmall,hr] with n hn he j
    rw [Real.norm_eq_abs,abs_abs,majorant]
    split
    · rename_i hj
      exact (he j hj).bound hc hj
    · rename_i hj
      exact (hn j (by_contra fun hf => hj (far_offset hf))).le
  constructor
  · exact hb.mono fun n hn => Summable.of_norm_bounded (majorant_sum K) hn
  · simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (f:=fun n j => |b n j|) (g:=fun _ => 0) (majorant_sum K) hv hb

end Kpz.ModeExclusion
