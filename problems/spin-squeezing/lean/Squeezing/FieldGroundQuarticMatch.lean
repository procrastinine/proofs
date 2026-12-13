module

public import Squeezing.FieldGroundQuartic

@[expose] public section

/-!
# Simultaneous thermal order, field squeezing and quench obstruction

All conclusions in the last theorem are for the same growing Hamiltonians.
The Gibbs energy at a fixed positive temperature is the energy of the
aligned product exactly. Although low-field ground states achieve
Heisenberg scaling, the free evolution from this product fails to give
scalable squeezing even with an unrestricted clock.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture Axial Filter QuarticThermal
open scoped InnerProductSpace Topology

variable {f : Family} {s h p : ℕ → ℝ}

theorem quartic_heisenberg
    (w : WellFamily f (fun _ => 0) (fun k => s k/(f.sites k:ℝ)^3) 1)
    (ht : Tendsto s atTop (𝓝 1)) (hs : ∀ k, 0 < s k) :
    let u (k : ℕ) := s k/(f.sites k:ℝ)^4
    Tendsto u atTop (𝓝 0) ∧ (∀ᶠ k in atTop, 0 < u k) ∧
      EntireTarget f u (fun k => 1/f.sites k) := by
  have hw := w.heisenberg
  have he : (fun k => (0+s k/(f.sites k:ℝ)^3)/f.sites k) =
      (fun k => s k/(f.sites k:ℝ)^4) := by
    funext k
    simp only [zero_add,div_eq_mul_inv,←inv_pow]
    ring
  rw [he] at hw
  refine ⟨?_,?_,hw⟩
  · simpa only [mul_zero,zero_pow (by decide : 4 ≠ 0),one_mul,inv_pow,div_eq_mul_inv]
      using! ht.mul ((inverse_volume f).pow 4)
  filter_upwards [family_nonempty f] with k hk
  exact div_pos (hs k) (by positivity)

theorem quartic_scalable_iff
    (w : WellFamily f (fun _ => 0) (fun k => s k/(f.sites k:ℝ)^3) 1)
    (ht : Tendsto s atTop (𝓝 1)) (hs : ∀ k, 0 < s k)
    (he : ∀ k, Even (f.sites k)) (hh : ∀ᶠ k in atTop, 0 < h k) :
    ScalableAt f h ↔ Tendsto (fun k => h k*f.sites k) atTop (𝓝 0) ∧
      ∃ β : ℝ, 0 < β ∧ ∀ᶠ k in atTop, β ≤ h k*(f.sites k:ℝ)^4 := by
  have hr : wellRatio f (fun _ => 0) (fun k => s k/(f.sites k:ℝ)^3) h =ᶠ[atTop]
      fun k => h k*f.sites k/s k := by
    filter_upwards [family_nonempty f] with k hn
    have hsk := hs k
    unfold wellRatio
    rw [zero_mul,zero_add]
    field_simp
  rw [w.scalable_iff hh,tendsto_congr' hr]
  constructor
  · rintro ⟨hv,β,hβ,hl⟩
    refine ⟨?_,β/2,by positivity,?_⟩
    · have hq : ∀ k, h k*f.sites k/s k*s k = h k*f.sites k :=
        fun k => div_mul_cancel₀ _ (hs k).ne'
      simpa only [hq,zero_mul] using! hv.mul ht
    filter_upwards [hl,family_nonempty f,ht.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))]
      with k hk hn hsk
    have hv' := hk.resolve_left (Nat.not_odd_iff_even.mpr (he k))
    rw [zero_add,←mul_div_assoc,div_le_iff₀ (by positivity)] at hv'
    linarith only [hv',mul_le_mul_of_nonneg_left hsk.le hβ.le]
  rintro ⟨hv,β,hβ,hl⟩
  refine ⟨by simpa using! hv.div ht one_ne_zero,β/2,by positivity,?_⟩
  filter_upwards [hl,family_nonempty f,ht.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))]
    with k hk hn hsk
  right
  rw [zero_add,←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hk,mul_le_mul_of_nonneg_left hsk.le hβ.le]

theorem quartic_field_counterexample :
    ∃ (f : Family) (β : ℝ) (s : ℕ → ℝ), 0 < β ∧ chargeInvariant f ∧
      exactMatch f β ∧ ordered f β ∧ Broken f ∧ WeakHeisenberg f ∧
      Tendsto s atTop (𝓝 1) ∧ (∀ k, 0 < s k) ∧
      EntireTarget f (fun k => s k/(f.sites k:ℝ)^4) (fun k => 1/f.sites k) ∧
      (∀ h : ℕ → ℝ, (∀ᶠ k in atTop, 0 < h k) →
        (ScalableAt f h ↔ Tendsto (fun k => h k*f.sites k) atTop (𝓝 0) ∧
          ∃ b : ℝ, 0 < b ∧ ∀ᶠ k in atTop, b ≤ h k*(f.sites k:ℝ)^4)) ∧
      ∀ T : ℕ → ℝ, ¬ gainWithin f T := by
  obtain ⟨β,hβ,φ,hφ,s,ht,hs,hz,hm,ho⟩ := fixed_temperature (b:=0) le_rfl zero_le_one
  let f := EnergyScale.rescale (cells 0) φ hφ s
  have w : WellFamily f (fun _ => 0) (fun k => s k/(f.sites k:ℝ)^3) 1 :=
    quartic_family φ hφ s hs
  obtain ⟨hu,hp,hh⟩ := quartic_heisenberg w ht hs
  have hH : WeakHeisenberg f := ⟨_,hu,hp,hh⟩
  have he (k : ℕ) : Even (f.sites k) := by
    change Even (64*(φ k+4))
    exact Even.mul_right (by decide) _
  exact ⟨f,β,s,(Polarized.hot_positive (by norm_num : (0:ℝ) ≤ 1/32)).trans_le hβ.1,
    hz,hm,ho,hH.weaklySelectable.broken,hH,ht,hs,hh,
    fun _ => quartic_scalable_iff w ht hs he,no_window φ hφ s⟩

end Squeezing.FieldGround
