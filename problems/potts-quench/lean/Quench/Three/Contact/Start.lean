module

public import Quench.Three.Contact.Anchor

/-!
# A lower bound for every shorter block

Once the larger square forces a nonzero vacuum amplitude, the low
momentum portion of the magnetic profile gives a lower bound for
each fixed block fraction. The second side may be arbitrarily long.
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

variable {R a₀ δ c₀ : ℝ}

theorem Anchored.lower (h : Anchored f c₀ R a₀) (hr : Reference f γ₀ ζ₀)
    (ha : 0 < a₀) (hz : z ∈ Set.Ioc (0:ℝ) 1)
    (hl : Tendsto L l atTop) (hn : Ratio l N L R) (hj : Ratio l J L z)
    (hJ : ∀ᶠ i in l, J i ≤ L i) (hM : ∀ᶠ i in l, L i ≤ M i)
    (hm : ∀ᶠ i in l, c₀ * ceiling f γ₀ (N i) ≤ meanSpin normalization f (N i)) :
    ∀ᶠ i in l, lowScale/32 * a₀ * z^(-η₀) * ceiling f γ₀ (L i) ≤
      moment normalization f (L i) (M i) (J i) := by
  obtain ⟨L',hL,he⟩ := always_positive hl
  let := hL
  have hl' := hl.congr' he.symm
  have hn' : Ratio l N L' R := by
    unfold Ratio at *
    exact hn.congr' (he.mono fun i hi => by simp only [hi])
  have hj' : Ratio l J L' z := by
    unfold Ratio at *
    exact hj.congr' (he.mono fun i hi => by simp only [hi])
  obtain ⟨S,ho⟩ := select_rows L'
  apply contact_eventually
  intro v hv
  have ht := hl'.mono_left hv
  obtain ⟨w,a,ht',hw,ha',hp⟩ := reference_table hr (by norm_num) ht ho
  have h₁ := h ht (Tendsto.mono_left hn' hv) (hm.filter_mono hv) ho ht' hp ha'
  have h₂ : ∀ᶠ i in v, 0 < ceiling f γ₀ (L' i) :=
    .of_forall fun _ => ceiling_pos hr.centred hr.unit _ (NeZero.pos _)
  have hb := hw.block_lower ht' hp (ha.trans_le h₁) h₂ ht (Tendsto.mono_left hj' hv) hz
  filter_upwards [hb,vacuum_base_one S ht,h₂,he.filter_mono hv,hJ.filter_mono hv,
    hM.filter_mono hv] with i hi hi' hx he' hJ' hM'
  rw [← he'] at hJ' hM' ⊢
  have h₃ := lowScale_pos
  have hz' := hz.1
  refine le_trans ?_ (hi.trans (vacuumBlock_le (S i) (ho i) f hJ' hM' hi'))
  gcongr

/-- A single thinner aspect starts the lower contact estimate,
simultaneously for all sufficiently small fixed block fractions. -/
theorem start_contact (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) (hc : 0 < c₀) :
    ∃ p ∈ Set.Ioo (0:ℝ) 1, ∃ c : ℝ, 0 < c ∧
      ∀ δ ∈ Set.Ioo (0:ℝ) (p/2), ∀ {ι : Type} {l : Filter ι} {N L M J : ι → ℕ},
      Tendsto N l atTop → Ratio l J N δ → Ratio l L N p → (∀ᶠ i in l, L i ≤ M i) →
      (∀ᶠ i in l, c₀ * ceiling f γ₀ (N i) ≤ meanSpin normalization f (N i)) →
      ∀ᶠ i in l, c * δ^(-η₀) * ceiling f γ₀ (N i) ≤
        moment normalization f (L i) (M i) (J i) := by
  have h := spin_reference hf hv
  obtain ⟨R,a₀,hR,ha,hs⟩ := choose_start h hc
  have hr := zero_lt_one.trans hR
  let p := 1/R
  have hp : 0 < p := by unfold p; positivity
  have hp' : p < 1 := (div_lt_one hr).mpr hR
  have hpR : 1/p = R := one_div_one_div R
  obtain ⟨C,hC,hu⟩ := Contact.larger (b := R+1) f (show 0 ≤ γ₀ by norm_num)
  have hv' := lowScale_pos
  refine ⟨p,⟨hp,hp'⟩,lowScale/32 * a₀ / (p^(-η₀)*C),by positivity,?_⟩
  intro δ hδ ι l N L M J hn hj hl hM hm
  have hd := hδ.1
  have hdp : δ < p := hδ.2.trans (half_lt_self hp)
  have hn' := (ratio_self hn).scale hl hp hn
  rw [hpR] at hn'
  have hl' := ratio_large hn hl hp
  have hJ := (hj.compare hl hdp).mono fun _ hi => hi.le
  have hz : δ/p ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hp).mpr hdp.le⟩
  have hb := hs.lower h ha hz hl' hn' (hj.scale hl hp hn) hJ hM hm
  have hL := (ratio_self hl').compare hn' hR
  unfold Ratio at hn'
  filter_upwards [hb,hL,hl'.eventually (eventually_gt_atTop 0),
    hn'.eventually (gt_mem_nhds (lt_add_one R))] with i hi hi' hx hx'
  have h₁ := hu _ _ hx hi'.le (le_of_lt ((div_lt_iff₀ (by positivity)).mp hx'))
  refine le_trans (mul_le_mul_of_nonneg_left h₁ (by positivity)) (le_trans (le_of_eq ?_) hi)
  rw [div_rpow hd.le hp.le]
  field_simp

end Quench.Potts.Three.Magnetic
end
