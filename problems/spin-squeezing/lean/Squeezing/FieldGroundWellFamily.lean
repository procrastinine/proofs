module

public import Squeezing.FieldGroundWellWindow

@[expose] public section

/-!
# Field targets along an arbitrary sequence of axial potentials

The response at a vanishing target is determined by the two positive
coefficients and parity. The coefficients may cross over at any size
and either coefficient may vanish.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture Axial Filter
open scoped InnerProductSpace Topology

variable {f : Family} {a c h p : ℕ → ℝ} {L : ℝ}

/-- A common comparison constant suffices even when the potentials and
charge-conserving backgrounds change at every size. -/
def WellFamily (f : Family) (a c : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ᶠ k in atTop, EdgeWell (f.H k) (a k) (c k) L

def WellRange (f : Family) (a c h p : ℕ → ℝ) : Prop :=
  ∃ β A : ℝ, 0 < β ∧ 0 < A ∧ ∀ᶠ k in atTop,
    (Odd (f.sites k) ∨ β*(a k+c k) ≤ h k*f.sites k) ∧
    h k ≤ A*ceiling (f.sites k) (a k) (c k) (p k)

theorem WellFamily.factor (w : WellFamily f a c L) : 0 < L := by
  obtain ⟨_,hk⟩ := w.exists
  exact zero_lt_one.trans_le hk.control.2.2.2

theorem WellRange.entire (hs : WellRange f a c h p) (w : WellFamily f a c L)
    (hh : ∀ᶠ k in atTop, 0 < h k) (hp : ∀ᶠ k in atTop, 1 ≤ f.sites k*p k) :
    EntireTarget f h p := by
  obtain ⟨β,A,hβ,hA,hs⟩ := hs
  have hL := w.factor
  have hb : 0 < β/L := by positivity
  have hm := wellContrast_pos hL hb
  refine ⟨wellContrast L (β/L),wellFactor (wellContrast L (β/L)) L A,hm,
    by unfold wellFactor; positivity,?_⟩
  filter_upwards [w,hs,hh,hp,family_nonempty f] with k hw ht hkh hkp hn
  intro e ψ g
  exact hw.upper g hn hkh hkp hb hA (by rw [div_mul_cancel₀ _ hL.ne']; exact ht.1) ht.2

theorem FieldTarget.wellRange (hw : FieldTarget f h p) (w : WellFamily f a c L)
    (hh : ∀ᶠ k in atTop, 0 < h k) (hp : ∀ᶠ k in atTop, 1 ≤ f.sites k*p k)
    (ht : Tendsto p atTop (𝓝 0)) : WellRange f a c h p := by
  obtain ⟨m,B,hm,hB,hw⟩ := hw
  have hL := w.factor
  have hu : Tendsto (fun k => 3*B*p k) atTop (𝓝 0) := by simpa using! ht.const_mul (3*B)
  refine ⟨m,(necessaryFactor m L B)^3,hm,by unfold necessaryFactor; positivity,?_⟩
  filter_upwards [w,hw,hh,hp,hu.eventually (gt_mem_nhds (sq_pos_of_pos hm)),
    family_nonempty f] with k hk hkw hkh hkp hku hn
  obtain ⟨_,_,g,hx,hsq⟩ := hkw
  exact hk.lower g hn hkh hkp hm hB hku.le hx hsq

theorem WellFamily.target_iff (w : WellFamily f a c L)
    (hh : ∀ᶠ k in atTop, 0 < h k) (hp : ∀ᶠ k in atTop, 1 ≤ f.sites k*p k)
    (ht : Tendsto p atTop (𝓝 0)) : FieldTarget f h p ↔ WellRange f a c h p :=
  ⟨fun h => h.wellRange w hh hp ht,fun h => (h.entire w hh hp).some⟩

theorem WellFamily.entire_iff (w : WellFamily f a c L)
    (hh : ∀ᶠ k in atTop, 0 < h k) (hp : ∀ᶠ k in atTop, 1 ≤ f.sites k*p k)
    (ht : Tendsto p atTop (𝓝 0)) : EntireTarget f h p ↔ WellRange f a c h p :=
  ⟨fun h => h.some.wellRange w hh hp ht,fun h => h.entire w hh hp⟩

theorem ceiling_inverse {n : ℕ} (hn : 0 < (n:ℝ)) (a c : ℝ) :
    ceiling n a c (1/n) = (a+c)/n := by
  unfold ceiling
  field_simp

theorem inverse_target (f : Family) : ∀ᶠ k in atTop, 1 ≤ f.sites k * (1/(f.sites k:ℝ)) := by
  filter_upwards [family_nonempty f] with k hn
  rw [mul_one_div,div_self hn.ne']

/-- In particular the entire ground space achieves the inverse-volume
target at the scale (a+c)/N. -/
theorem WellFamily.heisenberg (w : WellFamily f a c L) :
    EntireTarget f (fun k => (a k+c k)/f.sites k) (fun k => 1/f.sites k) := by
  have hh : ∀ᶠ k in atTop, 0 < (a k+c k)/f.sites k := by
    filter_upwards [w,family_nonempty f] with k hk hn
    exact div_pos hk.control.2.2.1 hn
  apply WellRange.entire (a:=a) (c:=c) _ w hh (inverse_target f)
  refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
  filter_upwards [family_nonempty f] with k hn
  rw [ceiling_inverse hn,div_mul_cancel₀ _ hn.ne',one_mul,one_mul]
  exact ⟨Or.inr le_rfl,le_rfl⟩

end Squeezing.FieldGround
