module

public import Squeezing.FieldGroundScaling
public import Squeezing.FieldGroundComparisonBounds

@[expose] public section

/-!
# Robust field selection at any vanishing target

A common quadratic form comparison gives a characterization in terms
of a rotational reference magnet. The actual Hamiltonian can mix charge
sectors and spin multiplets. A single field multiplier realizes every
target that can be achieved with a nonvanishing mean.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators HybridCasimir Conjecture ChargeTorque Filter
open scoped InnerProductSpace Topology

variable {f : Family} {K : (k : ℕ) → Op (f.sites k)} {a E p : ℕ → ℝ} {C : ℝ}

theorem EnergyWindow.controlled (ho : EnergyWindow f K a E p)
    (he : ∀ k, ∃ v, Ground (K k) (E k) v)
    (hc : ∀ᶠ k in atTop, FormControl (f.H k) (K k) (a k) C (p k))
    (hp : ∀ᶠ k in atTop, 1 ≤ f.sites k*p k) : ControlledTarget f a p := by
  obtain ⟨F,r,hr,h⟩ := ho
  obtain ⟨_,hi⟩ := hc.exists
  have hC := zero_lt_one.trans_le hi.factor
  let d := (2*|F|+1)/r
  let m := Real.sqrt (r/8)
  let A := 2*(C*(d+4)+C)/m
  have hd : 0 < d := by unfold d; positivity
  have hm : 0 < m := by unfold m; positivity
  have hA : 0 < A := by unfold A; positivity
  have hs : 2*F ≤ d*r := by
    unfold d
    rw [div_mul_cancel₀ _ hr.ne']
    linarith [le_abs_self F]
  have ht : 2*(C*(d+4)+C) ≤ A*m := (div_mul_cancel₀ _ hm.ne').symm.le
  refine ⟨A,m/2,comparisonCost C A (m/2),hA,by positivity,by unfold comparisonCost; positivity,?_⟩
  filter_upwards [h,hc,hp,large_order_size f hr,family_nonempty f] with k hk hkc hkp hN hn
  obtain ⟨v,hv,hE,hspin⟩ := hk
  obtain ⟨_,g₀⟩ := he k
  intro e ψ g
  exact hkc.selection g₀ g hn hkp hr hd hs hA ht hN hv hE hspin

theorem SelectedTarget.controlled_window (hw : SelectedTarget f p)
    (he : ∀ k, ∃ v, Ground (K k) (E k) v)
    (hc : ∀ᶠ k in atTop, FormControl (f.H k) (K k) (a k) C (p k))
    (hp : ∀ᶠ k in atTop, 1 ≤ f.sites k*p k) (ht : Tendsto p atTop (𝓝 0)) :
    EnergyWindow f K a E p := by
  obtain ⟨m,B,hm,hB,h⟩ := hw
  have hl : Tendsto (fun k => 3*B*p k) atTop (𝓝 0) := by simpa using! ht.const_mul (3*B)
  have hs : ∀ᶠ k in atTop, 3*B*p k < m^2 := hl.eventually (gt_mem_nhds (sq_pos_of_pos hm))
  refine ⟨3*C+ceilingFactor C B m,m^2,sq_pos_of_pos hm,?_⟩
  filter_upwards [h,hc,hp,hs,family_nonempty f] with k hk hkc hkp hks hn
  obtain ⟨h,e,ψ,hh,g,hx,hw⟩ := hk
  obtain ⟨_,g₀⟩ := he k
  exact ⟨ψ,g.unit,hkc.certificate g₀ g hn hh hm hB hkp hx hw hks.le⟩

/-- From microscopic order at energy scale a(Np)² to an ordinary spin
readout and back. The comparison is the only relation between H and K. -/
theorem robust_window_iff (he : ∀ k, ∃ v, Ground (K k) (E k) v)
    (hc : ∀ᶠ k in atTop, FormControl (f.H k) (K k) (a k) C (p k))
    (hp : ∀ᶠ k in atTop, 1 ≤ f.sites k*p k) (ht : Tendsto p atTop (𝓝 0)) :
    EnergyWindow f K a E p ↔ SelectedTarget f p := by
  have ha : ∀ᶠ k in atTop, 0 < a k := hc.mono fun _ h => h.positive
  exact ⟨fun h => (h.controlled he hc hp).selected ha hp,
    fun h => h.controlled_window he hc hp ht⟩

theorem robust_uniform_iff (he : ∀ k, ∃ v, Ground (K k) (E k) v)
    (hc : ∀ᶠ k in atTop, FormControl (f.H k) (K k) (a k) C (p k))
    (hp : ∀ᶠ k in atTop, 1 ≤ f.sites k*p k) (ht : Tendsto p atTop (𝓝 0)) :
    SelectedTarget f p ↔ ControlledTarget f a p := by
  have ha : ∀ᶠ k in atTop, 0 < a k := hc.mono fun _ h => h.positive
  exact ⟨fun h => (h.controlled_window he hc hp ht).controlled he hc hp,
    fun h => h.selected ha hp⟩

end Squeezing.FieldGround
