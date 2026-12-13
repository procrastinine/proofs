module

public import Squeezing.QuarticNecessary
public import Squeezing.ThermalClock

@[expose] public section

/-!
# Squeezing up to a time cubic in the volume

Until N³/24 the freedom to wait for revivals cannot compensate
for b N remaining bounded. Whenever gain is possible by a given
deadline, it is possible by the smaller of that deadline and N,
with near-full polarization throughout.
-/

noncomputable section
namespace Squeezing
open ChainOperators Conjecture Filter Axial QuarticThermal

theorem polarizedGainWithin.mono {f : Family} {S T : ℕ → ℝ}
    (h : polarizedGainWithin f S) (hle : ∀ᶠ k in atTop, S k ≤ T k) :
    polarizedGainWithin f T := by
  intro ε he
  filter_upwards [h ε he,hle] with k hk hl
  obtain ⟨t,⟨ht,ht'⟩,hw⟩ := hk
  exact ⟨t,⟨ht,ht'.trans hl⟩,hw⟩

namespace QuarticThermal
variable {f : Family} {T b : ℕ → ℝ}

theorem long_necessary (K : (k : ℕ) → Op (f.sites k)) (hK : ∀ k, Rotational (K k))
    (hb : ∀ᶠ k in atTop, 0 ≤ b k)
    (hH : ∀ k, f.H k = K k + profile (f.sites k) (potential (f.sites k) (b k)))
    (hT : ∀ᶠ k in atTop, T k ≤ (f.sites k:ℝ)^3/24) (h : gainWithin f T) :
    Tendsto (fun k => b k*T k) atTop atTop ∧
    Tendsto (fun k => b k*f.sites k) atTop atTop := by
  have hall (B : ℝ) : ∀ᶠ k in atTop, B ≤ b k*T k ∧ B ≤ b k*f.sites k := by
    let R := |B|+10^18
    let u := 1/(10^12*R)
    have hR : 0 < R := by unfold R; positivity
    have hu : 0 < u := by unfold u; positivity
    have hR' : 10^18 ≤ R := by unfold R; linarith only [abs_nonneg B]
    have hB : B ≤ R := by unfold R; linarith only [le_abs_self B]
    have hu' : u ≤ 1/10^18 := by
      unfold u
      rw [div_le_iff₀ (by positivity : 0 < 10^12*R)]
      linarith
    have hd : u^2 ≤ 1/10^36 := by
      linarith only [pow_le_pow_left₀ hu.le hu' 2]
    filter_upwards [h ((u^2)^2) (by positivity),hb,hT,
      f.growing.eventually (eventually_ge_atTop (10^10))] with k hk hb' ht hn
    obtain ⟨t,⟨ht0,ht'⟩,hw⟩ := hk
    rw [hH] at hw
    obtain ⟨h1,h2,_⟩ := ChargeWave.quartic_necessary (hK k) hn hb' ht0
      (ht'.trans ht) (by positivity) hd hw
    rw [Real.sqrt_sq hu.le] at h2
    have he : 10^12*R*u=1 := by unfold u; field_simp
    constructor
    · apply le_trans hB
      apply le_trans _ (mul_le_mul_of_nonneg_left ht' hb')
      apply (mul_le_mul_iff_of_pos_right hu).mp
      linarith only [he,h1,mul_le_mul_of_nonneg_left hu'
        (show 0 ≤ b k*t*u by positivity),show 0 ≤ b k*t*u by positivity]
    · apply le_trans hB
      apply (mul_le_mul_iff_of_pos_right hu).mp
      linarith only [he,h2]
  exact ⟨tendsto_atTop.2 fun B => (hall B).mono fun _ h => h.1,
    tendsto_atTop.2 fun B => (hall B).mono fun _ h => h.2⟩

theorem long_sufficient (K : (k : ℕ) → Op (f.sites k)) (hK : ∀ k, Rotational (K k))
    (hb : ∀ᶠ k in atTop, 0 ≤ b k)
    (hH : ∀ k, f.H k = K k + profile (f.sites k) (potential (f.sites k) (b k)))
    (h : Tendsto (fun k => b k*T k) atTop atTop ∧
      Tendsto (fun k => b k*f.sites k) atTop atTop) :
    polarizedGainWithin f (fun k => min (T k) (f.sites k:ℝ)) := by
  let d : BandFamily f := {
    K := K
    F := fun k => potential (f.sites k) (b k)
    b := b
    M := 1
    invariant := hK
    hamiltonian := hH
    increments := hb.mono fun _ hk => AxialBand.quartic _ hk }
  apply (d.clocks zero_le_one (Eventually.of_forall fun k => by
    rw [one_mul]; exact min_le_right _ _)).2.mpr
  apply tendsto_atTop.2
  intro B
  filter_upwards [h.1.eventually (eventually_ge_atTop B),
    h.2.eventually (eventually_ge_atTop B)] with k h1 h2
  change B ≤ b k * min (T k) (f.sites k:ℝ)
  rcases min_choice (T k) (f.sites k:ℝ) with h'|h' <;> rw [h'] <;> assumption

theorem long_clock (K : (k : ℕ) → Op (f.sites k)) (hK : ∀ k, Rotational (K k))
    (hb : ∀ᶠ k in atTop, 0 ≤ b k)
    (hH : ∀ k, f.H k = K k + profile (f.sites k) (potential (f.sites k) (b k)))
    (hT : ∀ᶠ k in atTop, T k ≤ (f.sites k:ℝ)^3/24) :
    (gainWithin f T ↔ Tendsto (fun k => b k*T k) atTop atTop ∧
      Tendsto (fun k => b k*f.sites k) atTop atTop) ∧
    (gainWithin f T ↔ polarizedGainWithin f (fun k => min (T k) (f.sites k:ℝ))) := by
  have hl := long_necessary K hK hb hH hT
  have hu := long_sufficient (T:=T) K hK hb hH
  have hw (h : polarizedGainWithin f (fun k => min (T k) (f.sites k:ℝ))) :
      gainWithin f T := (h.mono (Eventually.of_forall fun _ => min_le_left _ _)).gain
  exact ⟨⟨hl,fun h => hw (hu h)⟩,⟨fun h => hu (hl h),hw⟩⟩

end QuarticThermal
end Squeezing
