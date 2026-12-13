module

public import Squeezing.FieldGroundNoContrast

@[expose] public section

/-!
# A criterion for order with no contrast hypothesis on the readout

At a target cost p, taking the field proportional to p squared forces
a macroscopic mean whenever the target is reached. For a local model
with an ordered zero-field ground vector, smaller positive fields
always suffice if the contrast is left free.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture Filter
open scoped InnerProductSpace Topology

variable {f : Family} {E p h : ℕ → ℝ} {D a χ J β : ℝ} {r : ℕ}

def NoiseAt (f : Family) (h p : ℕ → ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ k in atTop, ∃ e ψ,
    Ground (field (f.H k) (jx (f.sites k)) (h k)) e ψ ∧ squeezeWitness ψ (B*p k)

def EntireNoiseAt (f : Family) (h p : ℕ → ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ k in atTop, ∀ e ψ,
    Ground (field (f.H k) (jx (f.sites k)) (h k)) e ψ → squeezeWitness ψ (B*p k)

def Ceiling (h p : ℕ → ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ k in atTop, h k ≤ A*(p k)^2

def UniformLocal (f : Family) (r : ℕ) (J : ℝ) : Prop :=
  ∀ᶠ k in atTop, Interaction (f.H k) r J

def GroundOrder (f : Family) (a : ℝ) : Prop :=
  ∀ᶠ k in atTop, ∃ E ψ,
    Ground (f.H k) E ψ ∧ a*(f.sites k:ℝ)^2 ≤ ‖jx (f.sites k) ψ‖^2

theorem FieldTarget.noise (t : FieldTarget f h p) : NoiseAt f h p := by
  obtain ⟨_,B,_,hb,ht⟩ := t
  refine ⟨B,hb,?_⟩
  filter_upwards [ht] with k hk
  obtain ⟨e,ψ,g,_,hw⟩ := hk
  exact ⟨e,ψ,g,hw⟩

theorem EntireNoiseAt.some (t : EntireNoiseAt f h p) : NoiseAt f h p := by
  obtain ⟨B,hb,ht⟩ := t
  refine ⟨B,hb,?_⟩
  filter_upwards [ht] with k hk
  obtain ⟨e,ψ,g⟩ := field_ground_exists (family_hermitian f k) (h k)
  exact ⟨e,ψ,g,hk e ψ g⟩

theorem Ceiling.vanishes (c : Ceiling h p) (hh : ∀ᶠ k in atTop, 0 < h k)
    (ht : Tendsto p atTop (𝓝 0)) : Tendsto h atTop (𝓝 0) := by
  obtain ⟨A,_,ha⟩ := c
  have hu : Tendsto (fun k => A*(p k)^2) atTop (𝓝 0) := by simpa using! (ht.pow 2).const_mul A
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (hh.mono fun _ hk => hk.le) ha

theorem NoiseAt.polarized (t : NoiseAt f h p)
    (hc : chargeInvariant f) (hd : Extensive f D) (hD : 0 ≤ D)
    (hr : UniformResponse f χ) (hχ : 0 < χ)
    (hb : 0 < β) (hs : ∀ᶠ k in atTop, β*(p k)^2 ≤ h k)
    (hh : ∀ᶠ k in atTop, 0 < h k ∧ h k ≤ 1) :
    FieldTarget f h p := by
  obtain ⟨B,hB,t⟩ := t
  let C := 8*B^2*(D+1/2+χ)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨β/C,B,by positivity,hB,?_⟩
  filter_upwards [t,hd,hr,hs,hh,family_nonempty f] with k ht hkd hkr hks hkh hn
  obtain ⟨e,ψ,g,hw⟩ := ht
  refine ⟨e,ψ,g,?_,hw⟩
  have hp : 0 < p k := by
    have h := heisenberg g.unit hw
    exact pos_of_mul_pos_right (pos_of_mul_pos_left (zero_lt_one.trans_le h) hn.le) hB.le
  have h := hkr.inverse (hc k) g hn hkh.1 hkh.2 hχ hkd hw
  rw [div_mul_eq_mul_div,div_le_iff₀ hC]
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hp)).mp
  unfold C
  linarith only [h,mul_le_mul_of_nonneg_right hks hn.le]

/-- A spin witness at a field of order p squared detects order in the
associated energy window. The field ground vector is allowed to depend
on volume. Its contrast has no prescribed lower bound. -/
theorem order_iff_noise_at_scale (hc : chargeInvariant f) (he : Edges f E)
    (hd : Extensive f D) (hD : 0 ≤ D) (hr : UniformResponse f χ) (hχ : 0 < χ)
    (hp : ∀ᶠ k in atTop, 1 ≤ f.sites k*p k) (ht : Tendsto p atTop (𝓝 0)) :
    OrderAt f E p ↔ ∃ A : ℝ, 0 < A ∧ NoiseAt f (fun k => A*(p k)^2) p := by
  constructor
  · intro ho
    obtain ⟨A,hA,hw⟩ := ho.entire hc he hd hr hχ hp
    exact ⟨A,hA,hw.some.noise⟩
  rintro ⟨A,hA,hw⟩
  have hu : Tendsto (fun k => A*(p k)^2) atTop (𝓝 0) := by simpa using! (ht.pow 2).const_mul A
  have hh : ∀ᶠ k in atTop, 0 < A*(p k)^2 ∧ A*(p k)^2 ≤ 1 := by
    filter_upwards [hp,family_nonempty f,hu.eventually (gt_mem_nhds zero_lt_one)] with k hk hn hk'
    have hp' := pos_of_mul_pos_right (zero_lt_one.trans_le hk) hn.le
    exact ⟨by positivity,hk'.le⟩
  apply (response_order_iff_target hc he hd hD hr hχ hp ht).mpr
  exact ⟨_,1,hh,hw.polarized hc hd hD hr hχ hA (Eventually.of_forall fun _ => le_rfl) hh⟩

theorem NoiseAt.ceiling (t : NoiseAt f h p) (hc : chargeInvariant f)
    (hr : UniformResponse f χ) (hχ : 0 < χ) (hl : UniformLocal f r J) (hk : 1 ≤ r)
    (hh : ∀ᶠ k in atTop, 0 < h k) (ht : Tendsto p atTop (𝓝 0)) : Ceiling h p := by
  obtain ⟨B,hB,t⟩ := t
  let R := floorConstant r J χ*B
  have hR : 0 < R := mul_pos (floorConstant_pos _ _ _) hB
  have hu : Tendsto (fun k => (R*p k)^2) atTop (𝓝 0) := by simpa using! (ht.const_mul R).pow 2
  refine ⟨2*R^2,by positivity,?_⟩
  filter_upwards [t,hr,hl,hh,family_nonempty f,
    hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with k ht hkr hkl hkh hn hs
  obtain ⟨_,_,g,hw⟩ := ht
  have h₀ := hkr.local_floor (hc k) g hn hkh hχ hkl hk hw
  rw [←mul_assoc] at h₀
  have h₁ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h₀ 2
  rw [Real.sq_sqrt (by positivity)] at h₁
  change h k / (h k+1) ≤ (R*p k)^2 at h₁
  rw [div_le_iff₀ (by positivity : 0 < h k+1)] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left hs.le hkh.le]

theorem GroundOrder.entire_noise (o : GroundOrder f a) (ha : 0 < a)
    (hc : chargeInvariant f) (hd : Extensive f D) (hD : 0 < D)
    (hr : UniformResponse f χ) (hχ : 0 < χ)
    (hh : ∀ᶠ k in atTop, 0 < h k)
    (hp : ∀ᶠ k in atTop, 1 ≤ f.sites k*p k) (c : Ceiling h p) :
    EntireNoiseAt f h p := by
  obtain ⟨A,hA,hs⟩ := c
  have hb := upperConstant_pos ha hχ D
  refine ⟨upperConstant a D χ*(1+Real.sqrt A),by positivity,?_⟩
  filter_upwards [o,hd,hr,hh,hp,hs,family_nonempty f] with k hko hkd hkr hkh hkp hks hn
  obtain ⟨E,v,g₀,hv⟩ := hko
  intro e ψ g
  have hp' := pos_of_mul_pos_right (zero_lt_one.trans_le hkp) hn.le
  refine readout_mono (hkr.ordered_readout (hc k) g₀ g hn hkh ha hχ hD hkd hv) ?_
  rw [mul_assoc,add_mul,one_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hb.le
  · rwa [div_le_iff₀' hn]
  rw [←Real.sqrt_sq hp'.le,←Real.sqrt_mul hA.le]
  exact Real.sqrt_le_sqrt hks

/-- For exactly ordered ground spaces there is no minimum field if
the cost alone is prescribed. -/
theorem GroundOrder.noise_iff (o : GroundOrder f a) (ha : 0 < a)
    (hc : chargeInvariant f) (hd : Extensive f D) (hD : 0 < D)
    (hr : UniformResponse f χ) (hχ : 0 < χ) (hl : UniformLocal f r J) (hk : 1 ≤ r)
    (hh : ∀ᶠ k in atTop, 0 < h k)
    (hp : ∀ᶠ k in atTop, 1 ≤ f.sites k*p k) (ht : Tendsto p atTop (𝓝 0)) :
    NoiseAt f h p ↔ Ceiling h p :=
  ⟨fun t => t.ceiling hc hr hχ hl hk hh ht,
    fun c => (o.entire_noise ha hc hd hD hr hχ hh hp c).some⟩

def ContrastRange (f : Family) (h p : ℕ → ℝ) : Prop :=
  Ceiling h p ∧ ∃ β : ℝ, 0 < β ∧ ∀ᶠ k in atTop, β ≤ h k*(f.sites k:ℝ)^2

theorem FieldTarget.contrast_range (t : FieldTarget f h p) (hc : chargeInvariant f)
    (hr : UniformResponse f χ) (hχ : 0 < χ) (hl : UniformLocal f r J) (hk : 1 ≤ r)
    (hh : ∀ᶠ k in atTop, 0 < h k) (ht : Tendsto p atTop (𝓝 0)) :
    ContrastRange f h p := by
  refine ⟨t.noise.ceiling hc hr hχ hl hk hh ht,?_⟩
  obtain ⟨m,_,hm,_,t⟩ := t
  refine ⟨m/(2*χ),by positivity,?_⟩
  filter_upwards [t,hr,hh,family_nonempty f] with k ht hkr hkh hn
  obtain ⟨e,ψ,g,hx,_⟩ := ht
  obtain ⟨_,_,g₀⟩ := ground_exists (family_hermitian f k)
  exact hkr.lower (hc k) g₀ g hχ hn hkh hx

theorem GroundOrder.entire_target (o : GroundOrder f a) (ha : 0 < a)
    (hc : chargeInvariant f) (hd : Extensive f D) (hD : 0 < D)
    (hr : UniformResponse f χ) (hχ : 0 < χ)
    (hh : ∀ᶠ k in atTop, 0 < h k)
    (hp : ∀ᶠ k in atTop, 1 ≤ f.sites k*p k) (c : ContrastRange f h p) :
    EntireTarget f h p := by
  obtain ⟨B,hB,t⟩ := o.entire_noise ha hc hd hD hr hχ hh hp c.1
  obtain ⟨β,hβ,hs⟩ := c.2
  let b := min 1 (2*a*β/D)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨4/5*b*a,B,by positivity,hB,?_⟩
  filter_upwards [o,hd,hh,hs,t,family_nonempty f] with k hk hkd hkh hks hkt hn
  obtain ⟨E,v,g₀,hv⟩ := hk
  intro e ψ g
  refine ⟨contrast_amplitude (hc k) hn g₀ g hkh hkd hv hb (min_le_left _ _) ?_,hkt _ _ g⟩
  have h₁ : b*D ≤ 2*a*β := (le_div_iff₀ hD).mp (min_le_right _ _)
  linarith only [h₁,mul_le_mul_of_nonneg_left hks (show 0 ≤ a by positivity)]

theorem GroundOrder.target_iff (o : GroundOrder f a) (ha : 0 < a)
    (hc : chargeInvariant f) (hd : Extensive f D) (hD : 0 < D)
    (hr : UniformResponse f χ) (hχ : 0 < χ) (hl : UniformLocal f r J) (hk : 1 ≤ r)
    (hh : ∀ᶠ k in atTop, 0 < h k)
    (hp : ∀ᶠ k in atTop, 1 ≤ f.sites k*p k) (ht : Tendsto p atTop (𝓝 0)) :
    FieldTarget f h p ↔ ContrastRange f h p :=
  ⟨fun t => t.contrast_range hc hr hχ hl hk hh ht,
    fun c => (o.entire_target ha hc hd hD hr hχ hh hp c).some⟩

/-- No restriction on the applied field is needed in the definition
of selectable squeezing with fixed positive contrast. -/
theorem UniformResponse.order_iff_selectable (hr : UniformResponse f χ)
    (hχ : 0 < χ) (hc : chargeInvariant f) (hl : UniformLocal f r J) (hk : 1 ≤ r) :
    Broken f ↔ Selectable f := by
  refine ⟨fun t => ((hr.order_iff_weaklySelectable hc).mp t).selectable,?_⟩
  rintro ⟨h,hh,t⟩
  obtain ⟨p,ht,_,hw⟩ := t.target
  have hu := (hw.noise.ceiling hc hr hχ hl hk hh ht).vanishes hh ht
  exact WeaklySelectable.broken ⟨h,hu,hh,t⟩

end Squeezing.FieldGround
