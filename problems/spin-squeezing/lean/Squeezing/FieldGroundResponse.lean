module

public import Squeezing.FieldGroundParabola

@[expose] public section

/-!
# An order criterion at each squeezing scale

In a family with uniform axial response, attaining cost O(p) at fixed
contrast in some bounded positive field is equivalent to an order
fluctuation of size N² in the energy window O(Np²) above the zero-field
edge. The field can then be chosen proportional to p². At no stage
is a rotationally invariant reference Hamiltonian assumed.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture Filter
open scoped InnerProductSpace Topology

variable {f : Family} {E h p : ℕ → ℝ} {χ D : ℝ}

def UniformResponse (f : Family) (χ : ℝ) : Prop :=
  ∀ᶠ k in atTop, AxialControl (f.H k) χ

/-- A large order fluctuation can be witnessed by any unit vector in
this mean-energy window. -/
def OrderAt (f : Family) (E p : ℕ → ℝ) : Prop :=
  ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ᶠ k in atTop, ∃ v : Space (f.sites k), ‖v‖ = 1 ∧
    expval (f.H k) v-E k ≤ C*(p k)^2*f.sites k ∧
    r*(f.sites k:ℝ)^2 ≤ ‖jx (f.sites k) v‖^2

/-- A selectable field may have arbitrary size dependence, with a
uniform upper bound. -/
def BoundedTarget (f : Family) (p : ℕ → ℝ) : Prop :=
  ∃ (h : ℕ → ℝ) (A : ℝ), (∀ᶠ k in atTop, 0 < h k ∧ h k ≤ A) ∧ FieldTarget f h p

theorem OrderAt.entire (ho : OrderAt f E p)
    (hc : chargeInvariant f) (he : Edges f E) (hd : Extensive f D)
    (hr : UniformResponse f χ) (hχ : 0 < χ) (hp : ∀ᶠ k in atTop, 1 ≤ f.sites k*p k) :
    ∃ A : ℝ, 0 < A ∧ EntireTarget f (fun k => A*(p k)^2) p := by
  obtain ⟨C,r,hC,hR,ho⟩ := ho
  let B := C+|D|
  have hB : 0 < B := by unfold B; positivity
  let A := 4*B/r
  have hA : 0 < A := by unfold A; positivity
  let m := r/2
  have hm : 0 < m := by unfold m; positivity
  refine ⟨A,hA,m,Real.sqrt (χ*A/(4*m^3)),hm,by positivity,?_⟩
  filter_upwards [ho,hd,hr,hp,family_nonempty f] with k hk hkd hkr hkp hn
  obtain ⟨v,hv,hE,hX⟩ := hk
  obtain ⟨_,g₀⟩ := he k
  intro e ψ g
  have hp' := pos_of_mul_pos_right (zero_lt_one.trans_le hkp) hn.le
  have hh : 0 < A*(p k)^2 := by positivity
  have hx : m*f.sites k ≤ expval (jx (f.sites k)) ψ := by
    refine density_magnetization (ε:=B*(p k)^2) (hc k) g₀ g hn hh hR hv ?_ hX ?_ ?_
    · unfold B
      linarith only [hE,(by positivity : 0 ≤ |D| *(p k)^2*f.sites k)]
    · apply hkd.trans
      have h₁ : D ≤ B := by unfold B; linarith only [hC,le_abs_self D]
      have h₂ := pow_le_pow_left₀ zero_le_one hkp 2
      linarith only [mul_le_mul_of_nonneg_right h₁ hn.le,
        mul_le_mul_of_nonneg_left h₂ (show 0 ≤ B*f.sites k by positivity)]
    unfold A
    field_simp
    exact le_rfl
  have hq := hkr.readout (hc k) g hn hh hm hx
  have hhq : Real.sqrt (χ*(A*(p k)^2)/(4*m^3)) = Real.sqrt (χ*A/(4*m^3))*p k := by
    rw [show χ*(A*(p k)^2)/(4*m^3) = χ*A/(4*m^3)*(p k)^2 by ring,
      Real.sqrt_mul (by positivity),Real.sqrt_sq hp'.le]
  rw [hhq] at hq
  exact ⟨hx,hq⟩

theorem FieldTarget.bounded_ceiling {A : ℝ} (hw : FieldTarget f h p)
    (hc : chargeInvariant f) (hd : Extensive f D) (hD : 0 ≤ D)
    (hr : UniformResponse f χ) (hχ : 0 < χ)
    (hh : ∀ᶠ k in atTop, 0 < h k ∧ h k ≤ A) (ht : Tendsto p atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, h k ≤ C*(p k)^2 := by
  obtain ⟨m,B,hm,hB,hw⟩ := hw
  obtain ⟨_,h₁,h₂⟩ := hh.exists
  have hA := h₁.trans_le h₂
  let R := 3*(Real.sqrt (D+1)+Real.sqrt (χ*A))*B/m^2
  have hR : 0 < R := by unfold R; positivity
  have hu : Tendsto (fun k => (R*p k)^2) atTop (𝓝 0) := by simpa using! (ht.const_mul R).pow 2
  refine ⟨2*R^2,by positivity,?_⟩
  filter_upwards [hw,hd,hr,hh,hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    family_nonempty f] with k hk hkd hkr hkh hs hn
  obtain ⟨e,ψ,g,hx,hq⟩ := hk
  have hlo := hkr.floor (hc k) g hn hkh.1 hkh.2 hD hχ hm hkd hx hq
  have hupper : ratio (f.sites k) (1/f.sites k) (h k) ≤ R*p k := by
    unfold R
    rw [div_mul_eq_mul_div,le_div_iff₀' (sq_pos_of_pos hm)]
    linarith only [hlo]
  have hb := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (ratio_pos (f.sites k) (by positivity) hkh.1).le hupper 2)
    (show 0 ≤ h k+(1/f.sites k)*f.sites k by have := hkh.1; positivity)
  rw [ratio_sq _ (by positivity) hkh.1,div_mul_cancel₀ _ hn.ne'] at hb
  linarith only [hb,mul_le_mul_of_nonneg_left hs.le hkh.1.le]

theorem BoundedTarget.order (hw : BoundedTarget f p)
    (hc : chargeInvariant f) (he : Edges f E) (hd : Extensive f D) (hD : 0 ≤ D)
    (hr : UniformResponse f χ) (hχ : 0 < χ) (ht : Tendsto p atTop (𝓝 0)) :
    OrderAt f E p := by
  obtain ⟨h,A,hh,hw⟩ := hw
  obtain ⟨C,hC,hb⟩ := hw.bounded_ceiling hc hd hD hr hχ hh ht
  obtain ⟨m,_,hm,_,hw⟩ := hw
  refine ⟨C,m^2,hC,sq_pos_of_pos hm,?_⟩
  filter_upwards [hw,hb,hh,family_nonempty f] with k hk hkb hkh hn
  obtain ⟨e,ψ,g,hx,_⟩ := hk
  obtain ⟨v,g₀⟩ := he k
  refine ⟨ψ,g.unit,?_,?_⟩
  · have hv := g.minimum v
    rw [g₀.unit,one_pow,mul_one,field_form,g₀.mean] at hv
    have hg := g.mean
    rw [field_form] at hg
    linarith only [hv,hg,mul_le_mul_of_nonneg_right hkb hn.le,
      mul_le_mul_of_nonneg_left (abs_le.mp (mean_magnitude v g₀.unit)).1 hkh.1.le,
      mul_le_mul_of_nonneg_left (abs_le.mp (mean_magnitude ψ g.unit)).2 hkh.1.le]
  rw [←mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    (hx.trans ((le_abs_self _).trans (mean_le_norm _ g.unit))) 2

theorem response_order_iff_target
    (hc : chargeInvariant f) (he : Edges f E) (hd : Extensive f D) (hD : 0 ≤ D)
    (hr : UniformResponse f χ) (hχ : 0 < χ)
    (hp : ∀ᶠ k in atTop, 1 ≤ f.sites k*p k) (ht : Tendsto p atTop (𝓝 0)) :
    OrderAt f E p ↔ BoundedTarget f p := by
  refine ⟨?_,fun h => h.order hc he hd hD hr hχ ht⟩
  intro h
  obtain ⟨A,hA,hw⟩ := h.entire hc he hd hr hχ hp
  have hu : Tendsto (fun k => A*(p k)^2) atTop (𝓝 0) := by simpa using! (ht.pow 2).const_mul A
  refine ⟨_,1,?_,hw.some⟩
  filter_upwards [hp,family_nonempty f,hu.eventually (gt_mem_nhds zero_lt_one)] with k hk hn hku
  have hp' := pos_of_mul_pos_right (zero_lt_one.trans_le hk) hn.le
  exact ⟨by positivity,hku.le⟩

theorem UniformResponse.stiff (hr : UniformResponse f χ) (hχ : 0 < χ)
    (hc : chargeInvariant f) (he : Edges f E) :
    StiffFamily f E (1/(2*χ)) 0 := by
  filter_upwards [hr,family_nonempty f] with k hk hn
  obtain ⟨_,g₀⟩ := he k
  exact hk.stiff (hc k) g₀ hχ hn

theorem UniformResponse.order_iff_heisenberg (hr : UniformResponse f χ) (hχ : 0 < χ)
    (hc : chargeInvariant f) (he : Edges f E) (hd : Extensive f D) :
    LowEnergyOrder f E ↔ FieldSqueezing f :=
  order_iff_field hc he hd (hr.stiff hχ hc he) (by positivity)

theorem UniformResponse.order_iff_weaklySelectable (hr : UniformResponse f χ)
    (hc : chargeInvariant f) : Broken f ↔ WeaklySelectable f := by
  refine ⟨?_,WeaklySelectable.broken⟩
  rintro ⟨m,hm,ho⟩
  let P (k : ℕ) (u : ℝ) := ∀ e ψ, Ground (field (f.H k) (jx (f.sites k)) u) e ψ →
    m*f.sites k ≤ expval (jx (f.sites k)) ψ
  obtain ⟨h,ht,hh,hp⟩ := vanishing_choice P ho
  let q (k : ℕ) := Real.sqrt (χ*h k/(4*m^3))
  have hq : Tendsto q atTop (𝓝 0) := by
    simpa [q] using! ((ht.const_mul χ).div_const (4*m^3)).sqrt
  refine ⟨h,ht,Eventually.of_forall hh,m,q,hm,hq,?_⟩
  filter_upwards [hr,hp,family_nonempty f] with k hk hkp hn
  obtain ⟨e,ψ,g⟩ := field_ground_exists (family_hermitian f k) (h k)
  have hx := hkp e ψ g
  exact ⟨e,ψ,g,hx,hk.readout (hc k) g hn (hh k) hm hx⟩

theorem UniformResponse.order_iff_density (hr : UniformResponse f χ)
    (hc : chargeInvariant f) (he : Edges f E) (hd : Extensive f D) :
    DensityOrder f E ↔ WeaklySelectable f :=
  (density_iff_broken hc he hd).trans (hr.order_iff_weaklySelectable hc)

end Squeezing.FieldGround
