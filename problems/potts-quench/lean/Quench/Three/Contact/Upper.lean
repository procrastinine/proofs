module

public import Quench.Three.Contact.Aspect

/-!
# The magnetic upper bound at short distances

Fix one aspect for which the excited contribution contracts by a
factor of two. At every step a smaller square sees a larger block
fraction. The uniform vacuum estimate bounds the remaining term
with the same exponent, so the induction stops at a macroscopic block.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Real SpinTorus FK Spectral RowSpectrum Modular
open Contact (Ratio)

local notation "η₀" => (4/15:ℝ)
local notation "γ₀" => (26/25:ℝ)
local notation "ζ₀" => (9/10:ℝ)

variable {f : Colour → ℝ} {γ ζ z a p c C : ℝ}
variable {ι : Type} {l : Filter ι} {v : Ultrafilter ι} {N L M J : ι → ℕ}

variable {R G V : ℝ}

/-- A bound at a single fixed block fraction, with a constant that
will be chosen uniformly in the fraction. -/
def UpperAt (f : Colour → ℝ) (C z : ℝ) :=
  ∀ {ι : Type} {l : Filter ι} {N J : ι → ℕ}, Tendsto N l atTop → Ratio l J N z →
    (∀ᶠ i in l, J i ≤ N i) → ∀ᶠ i in l, moment normalization f (N i) (N i) (J i) ≤
      C * z^(-η₀) * ceiling f γ₀ (N i)

theorem upper_step (h : Reference f γ₀ ζ₀) (hR : 1 < R)
    (hG : vacuumLoss R * R^γ₀ < G) (hE : excitedLoss R * R^γ₀ < 1/2)
    (hp : 0 < p) (hp' : p < 1) (hr : 1/p = R)
    (hC : 0 < C) (hV : 0 < V) (hcv : 2*G*V ≤ C)
    (hv : ∀ {ι : Type} {v : Ultrafilter ι} {N J : ι → ℕ}
      [∀ i, NeZero (N i)] {S : ∀ i, RowSpectrum Colour (N i)} {z : ℝ},
      Tendsto N v atTop → (∀ i, (S i).Orthonormal) →
      Ratio v J N z → z ∈ Set.Ioo (0:ℝ) (1/2) →
      ∀ᶠ i in v, vacuumBlock (S i) f (J i) ≤ V*z^(-η₀) * ceiling f γ₀ (N i))
    (hz : 0 < z) (hz' : z < p/2) (hb : UpperAt f C (z/p)) : UpperAt f C z := by
  intro ι l N J hn hj _
  obtain ⟨L,hL,hL'⟩ := always_positive (Contact.width_large hn hp)
  let := hL
  have hl := (Contact.width_large hn hp).congr' hL'.symm
  have hr₀ := ratio_congr (Contact.width_ratio hn hp) hL'
  have hn' := (ratio_self hn).scale hr₀ hp hn
  rw [hr] at hn'
  have hJ := (hj.compare hr₀ (show z < p by linarith)).mono fun _ hi => hi.le
  have hj' := hj.scale hr₀ hp hn
  have hj₀ := (ratio_large hn hj hz).eventually (eventually_gt_atTop 0)
  obtain ⟨S,ho⟩ := select_rows L
  have hw := weighted_thin h ho hl hn' hR hG hE hj₀ hJ
  have hh := hb hl hj' hJ
  have hz₀ : z/p ∈ Set.Ioo (0:ℝ) (1/2) :=
    ⟨by positivity,(div_lt_iff₀ hp).mpr (by linarith)⟩
  have hzp := hz₀.1
  apply contact_eventually
  intro v hv'
  have ht := hv (hl.mono_left hv') ho (Tendsto.mono_left hj' hv') hz₀
  filter_upwards [ht,hw.filter_mono hv',hh.filter_mono hv',
    (hn.eventually (eventually_gt_atTop 0)).filter_mono hv'] with i h₁ h₂ h₃ hi
  refine (h₂ _ _ (by positivity) (by positivity) h₁ h₃).trans
    (mul_le_mul_of_nonneg_right ?_ (ceiling_pos h.centred h.unit γ₀ hi).le)
  rw [← mul_assoc,← mul_assoc,← add_mul]
  have he : z ≤ z/p := le_div_self hz.le hp hp'.le
  exact mul_le_mul (by linarith) (rpow_le_rpow_of_nonpos hz he (by norm_num))
    (by positivity) hC.le

/-- The exponent in the lattice upper bound is twice the spin dimension.
Only the size threshold depends on the chosen fraction and sequence. -/
theorem upper_contact (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Set.Ioc (0:ℝ) 1, UpperAt f C z := by
  have h := spin_reference hf hv
  obtain ⟨R,G,hR,hG,hg,he⟩ := choose_aspect (show 0 < (1/2:ℝ) by norm_num)
  let p := 1/R
  have hr := zero_lt_one.trans hR
  have hp : 0 < p := by unfold p; positivity
  have hp' : p < 1 := (div_lt_one hr).mpr hR
  have hpR : 1/p = R := one_div_one_div R
  obtain ⟨V,hV,hu⟩ := vacuum_uniform h
  obtain ⟨B,hB,hb⟩ := block_coarse h (half_pos hp)
  let C := max B (2*G*V)
  have hbc : B ≤ C := le_max_left _ _
  have hC := hB.trans_le hbc
  have hcv : 2*G*V ≤ C := le_max_right _ _
  have base (z : ℝ) (hz : z ∈ Set.Ioc (0:ℝ) 1) (hz' : p/2 ≤ z) :
      UpperAt f C z := by
    intro ι l N J hn hj hJ
    filter_upwards [hb hz' hn hj hJ,hn.eventually (eventually_gt_atTop 0)] with i hi hi'
    refine hi.trans (mul_le_mul_of_nonneg_right (hbc.trans ?_)
      (ceiling_pos hf hv γ₀ hi').le)
    exact le_mul_of_one_le_right hC.le
      (one_le_rpow_of_pos_of_le_one_of_nonpos hz.1 hz.2 (by norm_num))
  have go (k : ℕ) : ∀ z ∈ Set.Ioc (0:ℝ) 1, p^k/2 ≤ z → UpperAt f C z := by
    induction k with
    | zero =>
      intro z hz h₀
      rw [pow_zero] at h₀
      exact base z hz (by linarith)
    | succ k ih =>
      intro z hz h₀
      rcases le_or_gt (p/2) z with hz'|hz'
      · exact base z hz hz'
      refine upper_step h hR hg he hp hp' hpR hC hV hcv hu hz.1 hz' (ih _ ?_ ?_)
      · exact ⟨div_pos hz.1 hp,(div_le_one hp).mpr (by linarith)⟩
      · rw [pow_succ] at h₀
        exact (le_div_iff₀ hp).mpr (by linarith)
  refine ⟨C,hC,?_⟩
  intro z hz
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hp').eventually
    (gt_mem_nhds hz.1)).exists
  exact go k z hz (by linarith [hz.1])

end Quench.Potts.Three.Magnetic
end
