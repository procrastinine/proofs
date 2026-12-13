module

public import Squeezing.FieldGroundWellFamily

@[expose] public section

/-!
# Thermodynamic order and Heisenberg scaling in a vanishing field

For the same class of axial potentials the existence of spontaneous
magnetization is equivalent to the existence of fields tending to zero
that yield inverse-volume squeezing throughout the ground space.
No assumption on the thermodynamic scaling of either coefficient is
needed. The sole obstruction is the even-volume lower field threshold.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture Axial Filter
open scoped InnerProductSpace Topology

variable {f : Family} {a c : ℕ → ℝ} {L : ℝ}

def WeakHeisenberg (f : Family) : Prop :=
  ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝 0) ∧ (∀ᶠ k in atTop, 0 < h k) ∧
    EntireTarget f h (fun k => 1/f.sites k)

theorem WeakHeisenberg.weaklySelectable (hw : WeakHeisenberg f) : WeaklySelectable f := by
  obtain ⟨h,ht,hh,hw⟩ := hw
  exact ⟨h,ht,hh,hw.some.scalable (inverse_volume f)⟩

def lowerField (f : Family) (a c : ℕ → ℝ) (k : ℕ) : ℝ :=
  if Even (f.sites k) then (a k+c k)/f.sites k else 0

theorem WellFamily.lower_vanishes (w : WellFamily f a c L) (ho : Broken f) :
    Tendsto (lowerField f a c) atTop (𝓝 0) := by
  obtain ⟨m,hm,ho⟩ := ho
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro d hd
    filter_upwards [w,family_nonempty f] with k hk hn
    unfold lowerField
    split
    · exact hd.trans (div_pos hk.control.2.2.1 hn)
    exact hd
  intro d hd
  have hh : 0 < d*m/2 := by positivity
  filter_upwards [w,family_nonempty f,ho _ hh] with k hk hn hm'
  unfold lowerField
  split
  · rename_i he
    obtain ⟨e,ψ,g⟩ := field_ground_exists (family_hermitian f k) (d*m/2)
    obtain ⟨A,K,E,hF,g'⟩ := hk.reduction g hh.le
    have h₁ := hF.even_threshold he g' hn hh.le
    have h₂ := mul_le_mul_of_nonneg_left (hm' e ψ g) hk.control.2.2.1.le
    rw [div_lt_iff₀ hn]
    apply (mul_lt_mul_iff_of_pos_right (mul_pos hm hn)).mp
    linarith only [h₁,h₂,(by positivity : 0 < d*m*(f.sites k:ℝ)^2)]
  exact hd

theorem WellFamily.weak_heisenberg (w : WellFamily f a c L)
    (ht : Tendsto (lowerField f a c) atTop (𝓝 0)) : WeakHeisenberg f := by
  let h (k : ℕ) := min ((a k+c k)/f.sites k) (lowerField f a c k + 1/(f.sites k:ℝ))
  have hh : ∀ᶠ k in atTop, 0 < h k := by
    filter_upwards [w,family_nonempty f] with k hk hn
    have hp := div_pos hk.control.2.2.1 hn
    apply lt_min hp
    unfold lowerField
    split <;> positivity
  have ht' : Tendsto h atTop (𝓝 0) := by
    have ht'' : Tendsto (fun k => lowerField f a c k + 1/(f.sites k:ℝ)) atTop (𝓝 0) :=
      by simpa using! ht.add (inverse_volume f)
    exact squeeze_zero' (hh.mono fun _ h => h.le)
      (Eventually.of_forall fun _ => min_le_right _ _) ht''
  refine ⟨h,ht',hh,WellRange.entire (a:=a) (c:=c) ?_ w hh (inverse_target f)⟩
  refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
  filter_upwards [family_nonempty f] with k hn
  rw [ceiling_inverse hn,one_mul,one_mul]
  refine ⟨?_,min_le_left _ _⟩
  rcases Nat.even_or_odd (f.sites k) with he|ho
  · right
    rw [← div_le_iff₀ hn]
    apply le_min le_rfl
    rw [lowerField,ite_eq_left he]
    exact le_add_of_nonneg_right (by positivity)
  exact Or.inl ho

theorem WellFamily.order_iff_limit (w : WellFamily f a c L) :
    Broken f ↔ Tendsto (lowerField f a c) atTop (𝓝 0) :=
  ⟨w.lower_vanishes,fun h => (w.weak_heisenberg h).weaklySelectable.broken⟩

theorem WellFamily.order_iff_heisenberg (w : WellFamily f a c L) :
    Broken f ↔ WeakHeisenberg f :=
  ⟨fun h => w.weak_heisenberg (w.lower_vanishes h),fun h => h.weaklySelectable.broken⟩

theorem WellFamily.order_iff_weaklySelectable (w : WellFamily f a c L) :
    Broken f ↔ WeaklySelectable f :=
  ⟨fun h => (w.order_iff_heisenberg.mp h).weaklySelectable,WeaklySelectable.broken⟩

end Squeezing.FieldGround
