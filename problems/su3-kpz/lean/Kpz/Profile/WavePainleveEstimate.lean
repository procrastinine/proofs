module

public import Kpz.Profile.WavePainleveComparison

/-!
# One-sided estimates from a differential inequality

These estimates apply to functions on a closed interval and to
primitives normalized by a limit at either end of the real line.
-/

@[expose] public section

noncomputable section

open Set Real Filter
open scoped Topology

namespace Kpz.Profile.Painleve

variable {f : ℝ → ℝ} {l r x y c t : ℝ}

lemma estimate (hxy : x ≤ y) (hd : ∀ z ∈ Icc x y,
    ∃ a, HasDerivWithinAt f a (Icc x y) z ∧ c ≤ a) :
    c*(y-x) ≤ f y - f x := by
  rcases hxy.eq_or_lt with h|h
  · simp [h]
  have hc : ContinuousOn f (Icc x y) := fun z hz => by
    obtain ⟨_,ha,_⟩ := hd z hz
    exact ha.continuousWithinAt
  have ht (z : ℝ) (hz : z ∈ Ioo x y) : HasDerivAt f (deriv f z) z ∧ c ≤ deriv f z := by
    obtain ⟨a,ha,ha'⟩ := hd z (Ioo_subset_Icc_self hz)
    have he := ha.hasDerivAt (Icc_mem_nhds hz.1 hz.2)
    rwa [he.deriv, and_iff_right he]
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) h hc (fun z hz => (ht z hz).1)
  exact (le_div_iff₀ (sub_pos.mpr h)).mp ((ht z hz).2.trans_eq he)

lemma growing (hxy : x ≤ y) (hd : ∀ z ∈ Icc x y,
    ∃ a, HasDerivAt f a z ∧ 0 ≤ a) : f x ≤ f y := by
  apply sub_nonneg.mp
  rw [← zero_mul (y-x)]
  apply estimate hxy
  intro z hz
  obtain ⟨a,ha,hb⟩ := hd z hz
  exact ⟨a,ha.hasDerivWithinAt,hb⟩

lemma falling (hxy : x ≤ y) (hd : ∀ z ∈ Icc x y,
    ∃ a, HasDerivAt f a z ∧ a ≤ 0) : f y ≤ f x := by
  apply neg_le_neg_iff.mp
  apply growing (f:=fun z => -f z) hxy
  intro z hz
  obtain ⟨a,ha,hb⟩ := hd z hz
  exact ⟨-a,ha.neg,neg_nonneg.mpr hb⟩

lemma right_limit (ht : Tendsto f atTop (𝓝 t))
    (hd : ∀ z, x ≤ z → ∃ a, HasDerivAt f a z ∧ a ≤ 0) : t ≤ f x := by
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop x] with y hy
  exact falling hy (fun z hz => hd z hz.1)

lemma left_limit (ht : Tendsto f atBot (𝓝 t))
    (hd : ∀ z, z ≤ x → ∃ a, HasDerivAt f a z ∧ 0 ≤ a) : t ≤ f x := by
  apply le_of_tendsto ht
  filter_upwards [eventually_le_atBot x] with y hy
  exact growing hy (fun z hz => hd z hz.2)

def tailExp (c s : ℝ) := exp (-(c*(s-36)))

lemma tail_pos (c s : ℝ) : 0 < tailExp c s := exp_pos _

lemma tail_le_one (hc : 0 ≤ c) (hs : 36 ≤ x) : tailExp c x ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc (sub_nonneg.mpr hs)))

lemma tail_deriv (c s : ℝ) : HasDerivAt (tailExp c) (-c * tailExp c s) s := by
  unfold tailExp
  convert ((((hasDerivAt_id' s).sub_const (36:ℝ)).const_mul c).neg.exp) using 1
  simp only [Pi.neg_apply]
  ring

lemma tail_limit (hc : 0 < c) : Tendsto (tailExp c) atTop (𝓝 0) := by
  have hx : Tendsto (fun x : ℝ => x-36) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [eventually_ge_atTop (b+36)] with s hs using (le_sub_iff_add_le.mpr hs)
  exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hx.const_mul_atTop hc))

/-- A one-sided bound at infinity, with no quantitative rate in the
normalization hypothesis. -/
lemma tail_control {d : ℝ} (ht : Tendsto f atTop (𝓝 t)) (hc : 0 < c)
    (hd : ∀ z, x ≤ z → ∃ a, HasDerivAt f a z ∧ a ≤ c*d*tailExp c z) :
    t ≤ f x + d*tailExp c x := by
  have hl := ht.add ((tail_limit hc).const_mul d)
  rw [mul_zero,add_zero] at hl
  apply right_limit hl
  intro z hz
  obtain ⟨a,ha,hb⟩ := hd z hz
  exact ⟨_,ha.add ((tail_deriv c z).const_mul d),by linarith only [hb]⟩

end Kpz.Profile.Painleve
