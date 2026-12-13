module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Maximum principles on a closed interval

At an interior maximum the first derivative vanishes and the second
derivative is nonpositive. At the right endpoint the derivative taken
from the left must be nonnegative.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace Kpz.Profile.Painleve

variable {a b s : ℝ} {f g : ℝ → ℝ}

lemma maximum_at_right (hab : a < b) (hm : IsMaxOn f (Icc a b) b)
    {v : ℝ} (hd : HasDerivWithinAt f v (Icc a b) b) : 0 ≤ v := by
  have ht : Tendsto (slope f b) (𝓝[<] b) (𝓝 v) := by
    apply (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
    apply nhdsWithin_le_of_mem
    filter_upwards [Ioo_mem_nhdsLT hab] with x hx
    exact ⟨⟨hx.1.le,hx.2.le⟩, hx.2.ne⟩
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT hab] with x hx
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm ⟨hx.1.le,hx.2.le⟩))
    (sub_nonpos.mpr hx.2.le)

lemma maximum_inside (hs : s ∈ Ioo a b) (hm : IsMaxOn f (Icc a b) s)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (g x) (Icc a b) x)
    {v : ℝ} (hdd : HasDerivWithinAt g v (Icc a b) s) :
    g s = 0 ∧ v ≤ 0 := by
  have hn := Icc_mem_nhds hs.1 hs.2
  have hz := (hm.isLocalMax hn).hasDerivAt_eq_zero
    ((hd s (Ioo_subset_Icc_self hs)).hasDerivAt hn)
  refine ⟨hz,?_⟩
  by_contra! hp
  have ht := (hdd.hasDerivAt hn).tendsto_slope.mono_left (nhdsGT_le_nhdsNE s)
  have he : ∀ᶠ x in 𝓝[>] s, 0 < g x ∧ x < b := by
    filter_upwards [ht.eventually (lt_mem_nhds hp),Ioo_mem_nhdsGT hs.2] with x hx hx'
    rw [slope_def_field,hz,sub_zero] at hx
    exact ⟨by simpa using (lt_div_iff₀ (sub_pos.mpr hx'.1)).mp hx,hx'.2⟩
  obtain ⟨t,ht₀,hst⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  have htb : t < b := (hst (right_mem_Ioc.mpr ht₀)).2
  have hc : ContinuousOn f (Icc s t) :=
    fun x hx => (hd x ⟨hs.1.le.trans hx.1,hx.2.trans htb.le⟩).continuousWithinAt.mono
      (Icc_subset_Icc hs.1.le htb.le)
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope f g ht₀ hc (fun x hx =>
    (hd x ⟨hs.1.le.trans hx.1.le,hx.2.le.trans htb.le⟩).hasDerivAt
      (Icc_mem_nhds (hs.1.trans hx.1) (hx.2.trans htb)))
  have hpos : 0 < g x := (hst ⟨hx.1,hx.2.le⟩).1
  rw [hx'] at hpos
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hm ⟨hs.1.le.trans (le_of_lt ht₀),htb.le⟩))
    (sub_nonneg.mpr (le_of_lt ht₀)))) hpos

end Kpz.Profile.Painleve
