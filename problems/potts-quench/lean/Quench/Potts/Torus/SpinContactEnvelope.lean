module

public import Quench.Potts.Torus.SpinContactAverage
public import Quench.Three.Fusion.Casimir

/-!
# Recovering the contact exponent from positive-time limits

An integrable bound is enough at microscopic separations. Away
from the contact assume a possibly better limiting power. The two
estimates give the better exponent for each block of fixed positive
aspect, even if estimates at a single coincident pair are much worse.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.SpinTorus

open Real Heat Three.Spectral

variable {ι : Type*} {v : Ultrafilter ι} {n j : ι → ℕ} {F : ι → ℕ → ℝ}
  {a b B z η L ε : ℝ}

/-- A positive-time estimate at every fixed ratio, with no restriction on
the value at coincident sites. -/
def Away (v : Ultrafilter ι) (n : ι → ℕ) (F : ι → ℕ → ℝ) (L η : ℝ) :=
  ∀ T : ι → ℕ, ∀ r ∈ Set.Ioo (0:ℝ) 1,
    Tendsto (fun i => (T i:ℝ)/n i) v (𝓝 r) →
    ∀ y : ℝ, L * r^(-η) < y → ∀ᶠ i in v, F i (T i) ≤ y

theorem Away.envelope (h : Away v n F L η) (hL : 0 ≤ L)
    (hn : Tendsto n v atTop) (hj : Tendsto (fun i => (j i:ℝ)/n i) v (𝓝 z))
    (hz : z < 1) (ha : a < b) (hε : 0 < ε)
    (hB : ∀ᶠ i in v, ∀ t < j i, F i t ≤ B * ((n i:ℝ)/(t+1:ℕ))^a) :
    ∀ᶠ i in v, ∀ t < j i, F i t ≤ L * ((n i:ℝ)/(t+1:ℕ))^η +
      ε * ((n i:ℝ)/(t+1:ℕ))^b := by
  classical
  let P (i : ι) (t : ℕ) := t < j i ∧ L * ((n i:ℝ)/(t+1:ℕ))^η +
      ε * ((n i:ℝ)/(t+1:ℕ))^b < F i t
  by_contra h₀
  have hbad : ∀ᶠ i in v, ∃ t, P i t := by
    refine (not_eventually.mp h₀).eventually.mono fun i hi => ?_
    push Not at hi
    exact hi
  let T (i : ι) := if hx : ∃ t, P i t then hx.choose else 0
  have hp : ∀ᶠ i in v, P i (T i) := by
    filter_upwards [hbad] with i hi
    rw [show T i = hi.choose from dite_eq_left hi]
    exact hi.choose_spec
  obtain ⟨c,hc,hc'⟩ := exists_between hz
  have hc₀ : ∀ᶠ i in v, (T i:ℝ)/n i ∈ Set.Icc (0:ℝ) c := by
    filter_upwards [hp,hj.eventually (gt_mem_nhds hc)] with i hi hh
    exact ⟨by positivity,le_trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hi.1.le) (Nat.cast_nonneg _)) hh.le⟩
  obtain ⟨r,hr,ht⟩ := compact_real hc₀
  have hs : Tendsto (fun i => (↑(T i+1:ℕ):ℝ)/n i) v (𝓝 r) := by
    have h₁ : Tendsto (fun i => (1:ℝ)/n i) v (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
    simpa only [Nat.cast_add,Nat.cast_one,add_div,add_zero] using ht.add h₁
  rcases hr.1.eq_or_lt with hr₀|hr₀
  · subst r
    have hx := (hs.rpow_const_nhds_zero (sub_pos.mpr ha)).const_mul B
    rw [mul_zero] at hx
    obtain ⟨i,hi,hb,hx',hi₀⟩ := (hp.and (hB.and
      ((hx.eventually (gt_mem_nhds hε)).and (hn.eventually (eventually_gt_atTop 0))))).exists
    apply hi.2.not_ge
    refine (hb _ hi.1).trans (le_add_of_nonneg_of_le (by positivity) ?_)
    let y : ℝ := (↑(T i+1:ℕ):ℝ)/n i
    have hy : 0 < y := by unfold y; positivity
    have hy' : (n i:ℝ)/(T i+1:ℕ) = y⁻¹ := by rw [show y = _ from rfl,inv_div]
    rw [hy',Real.inv_rpow hy.le,Real.inv_rpow hy.le,← Real.rpow_neg hy.le,
      ← Real.rpow_neg hy.le,show -a = (b-a)+ -b by ring,Real.rpow_add hy,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx'.le (by positivity)
  have hm := ((hs.rpow_const (p := -η) (.inl hr₀.ne')).const_mul L).add
    ((hs.rpow_const (p := -b) (.inl hr₀.ne')).const_mul ε)
  obtain ⟨y,hy,hy'⟩ := exists_between
    (lt_add_of_pos_right (L*r^(-η)) (show 0 < ε*r^(-b) by positivity))
  obtain ⟨i,hi,hh,hm'⟩ := (hp.and ((h T r ⟨hr₀,hr.2.trans_lt hc'⟩ ht y hy).and
    (hm.eventually (lt_mem_nhds hy')))).exists
  apply hi.2.not_ge
  refine hh.trans (hm'.le.trans_eq ?_)
  simp only [Real.rpow_neg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    ← Real.inv_rpow (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),inv_div]

theorem Away.window_upper (h : Away v n F L η) (hL : 0 ≤ L)
    (hn : Tendsto n v atTop) (hj : Tendsto (fun i => (j i:ℝ)/n i) v (𝓝 z))
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (ha : 0 ≤ a) (ha' : a < 1)
    (hη : 0 ≤ η) (hη' : η < 1)
    (hB : ∀ᶠ i in v, ∀ t < j i, F i t ≤ B * ((n i:ℝ)/(t+1:ℕ))^a)
    {d : ℝ} (hd : L*(2/(1-η)*z^(-η)) < d) :
    ∀ᶠ i in v, Heat.window (j i) (n i) (fun t _ => F i t) ≤ d := by
  obtain ⟨b,hb,hb'⟩ := exists_between ha'
  have hz₀ := hz.1
  let E := 2/(1-b)*z^(-b)
  have hE : 0 < E := by unfold E; positivity
  obtain ⟨ε,hε,hε'⟩ := exists_between
    (div_pos (sub_pos.mpr hd) hE)
  have hx : L*(2/(1-η)*z^(-η))+ε*E < d := by
    linarith [(lt_div_iff₀ hE).mp hε']
  have hv := (((hj.rpow_const (p := -η) (.inl hz₀.ne')).const_mul (2/(1-η))).const_mul L).add
    (((hj.rpow_const (p := -b) (.inl hz₀.ne')).const_mul (2/(1-b))).const_mul ε)
  filter_upwards [h.envelope hL hn hj hz.2 hb hε hB,
    hj.eventually (lt_mem_nhds hz₀),hv.eventually (gt_mem_nhds hx)] with i hi hi' hv'
  have hj₀ : 0 < j i := by
    by_contra! h₀
    have he := Nat.eq_zero_of_le_zero h₀
    change 0 < (j i:ℝ)/n i at hi'
    simp [he] at hi'
  refine le_trans (b := Heat.window (j i) (n i)
    (fun t _ => L*((n i:ℝ)/(t+1:ℕ))^η + ε*((n i:ℝ)/(t+1:ℕ))^b)) ?_ ?_
  · exact intervalMean_mono fun x => intervalMean_mono fun y => hi _ (distance_lt x y)
  have hv'' : L * (2/(1-η)*((n i:ℝ)/j i)^η)+ε * (2/(1-b)*((n i:ℝ)/j i)^b) < d := by
    simpa only [Real.rpow_neg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
      ← Real.inv_rpow (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),inv_div] using hv'
  refine le_trans ?_ hv''.le
  simp only [Heat.window,intervalMean_add,mul_intervalMean]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (contact_average hη hη' hj₀ _) hL)
    (mul_le_mul_of_nonneg_left (contact_average (ha.trans hb.le) hb' hj₀ _) hε.le)

end Quench.Potts.SpinTorus
end
