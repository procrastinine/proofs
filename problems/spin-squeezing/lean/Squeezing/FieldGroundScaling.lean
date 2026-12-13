module

public import Squeezing.FieldGroundWindowScale

@[expose] public section

/-!
# Characterizing any vanishing field-squeezing target

For rotational K with a positive penalty a Q², the target p determines
the width a(Np)² of the low-energy window of K relevant to the field
protocol. Total-spin order within this window is equivalent to achieving
the target up to a constant with nonvanishing contrast. The sufficient
field is a fixed multiple of a N p², even when p is not a power of N.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators HybridCasimir Conjecture ChargeTorque Filter
open scoped InnerProductSpace Topology

variable {f : Family} {E p : ℕ → ℝ}

/-- Total-spin order at the energy resolution associated to p. -/
def EnergyWindow (f : Family) (K : (k : ℕ) → Op (f.sites k)) (a E p : ℕ → ℝ) : Prop :=
  ∃ C r : ℝ, 0 < r ∧ ∀ᶠ k in atTop, ∃ v : Space (f.sites k), ‖v‖ = 1 ∧
    expval (K k) v - E k ≤ C*(a k*(f.sites k*p k)^2) ∧
    r*(f.sites k : ℝ)^2 ≤ expval (casimir (f.sites k)) v

def SpinWindow (D : Quadratic f) (E p : ℕ → ℝ) : Prop :=
  EnergyWindow f D.K D.a E p

/-- A field and a ground vector may both be chosen separately at each
volume. Only the contrast and target constants must be uniform. -/
def SelectedTarget (f : Family) (p : ℕ → ℝ) : Prop :=
  ∃ m B : ℝ, 0 < m ∧ 0 < B ∧ ∀ᶠ k in atTop, ∃ (h e : ℝ) (ψ : Space (f.sites k)),
    0 < h ∧ Ground (field (f.H k) (jx (f.sites k)) h) e ψ ∧
      m*f.sites k ≤ expval (jx (f.sites k)) ψ ∧ squeezeWitness ψ (B*p k)

/-- A single multiplier suffices at all volumes, and every ground vector
at the prescribed field achieves the target. -/
def ControlledTarget (f : Family) (a p : ℕ → ℝ) : Prop :=
  ∃ A m B : ℝ, 0 < A ∧ 0 < m ∧ 0 < B ∧ ∀ᶠ k in atTop, ∀ (e : ℝ) (ψ : Space (f.sites k)),
    Ground (field (f.H k) (jx (f.sites k)) (targetField (f.sites k) (a k) A (p k))) e ψ →
      m*f.sites k ≤ expval (jx (f.sites k)) ψ ∧ squeezeWitness ψ (B*p k)

def UniformTarget (D : Quadratic f) (p : ℕ → ℝ) : Prop :=
  ControlledTarget f D.a p

theorem SpinWindow.uniform {D : Quadratic f} (ho : SpinWindow D E p)
    (he : RotationalEdges D E) (ha : ∀ᶠ k in atTop, 0 < D.a k)
    (hp : ∀ᶠ k in atTop, 1 ≤ f.sites k*p k) : UniformTarget D p := by
  obtain ⟨C,r,hr,h⟩ := ho
  let d := (2*|C|+1)/r
  let m := Real.sqrt (r/8)
  let A := 2*(d+3)/m
  have hd : 0 < d := by unfold d; positivity
  have hm : 0 < m := by unfold m; positivity
  have hA : 0 < A := by unfold A; positivity
  have hs : 2*C ≤ d*r := by
    unfold d
    rw [div_mul_cancel₀ _ hr.ne']
    linarith [le_abs_self C]
  have ht : 2*(d+3) ≤ A*m := (div_mul_cancel₀ _ hm.ne').symm.le
  refine ⟨A,m/2,targetConstant A (m/2),hA,by positivity,by unfold targetConstant; positivity,?_⟩
  filter_upwards [h,ha,hp,large_order_size f hr,family_nonempty f] with k hk hka hkp hN hn
  obtain ⟨v,hv,hE,hc⟩ := hk
  obtain ⟨_,g₀⟩ := he k
  intro e ψ g
  rw [D.hamiltonian] at g
  exact window_selection (D.invariant k) g₀ g hka hn hkp hr hd hs hA ht hN hv hE hc

theorem ControlledTarget.selected {a : ℕ → ℝ} (ht : ControlledTarget f a p)
    (ha : ∀ᶠ k in atTop, 0 < a k) (hp : ∀ᶠ k in atTop, 1 ≤ f.sites k*p k) :
    SelectedTarget f p := by
  obtain ⟨A,m,B,hA,hm,hB,h⟩ := ht
  refine ⟨m,B,hm,hB,?_⟩
  filter_upwards [h,ha,hp,family_nonempty f] with k hk hka hkp hn
  let t := targetField (f.sites k) (a k) A (p k)
  have hs := scaled_symmetric (family_hermitian f k) (a k) (A*(f.sites k*p k)^2)
  obtain ⟨e,ψ,g⟩ := ground_exists hs
  exact ⟨t,e,ψ,target_positive hn hka hA hkp,g,hk e ψ g⟩

theorem UniformTarget.selected {D : Quadratic f} (ht : UniformTarget D p)
    (ha : ∀ᶠ k in atTop, 0 < D.a k) (hp : ∀ᶠ k in atTop, 1 ≤ f.sites k*p k) :
    SelectedTarget f p := ControlledTarget.selected ht ha hp

theorem SelectedTarget.window (hw : SelectedTarget f p) {D : Quadratic f}
    (he : RotationalEdges D E) (ha : ∀ᶠ k in atTop, 0 < D.a k)
    (hp : ∀ᶠ k in atTop, 1 ≤ f.sites k*p k) (ht : Tendsto p atTop (𝓝 0)) :
    SpinWindow D E p := by
  obtain ⟨m,B,hm,_,h⟩ := hw
  have hl : Tendsto (fun k => (72*(B*p k))^2) atTop (𝓝 0) := by
    simpa using! (((ht.const_mul B).const_mul 72).pow 2)
  have hs : ∀ᶠ k in atTop, (72*(B*p k))^2 < 1/2 :=
    hl.eventually (gt_mem_nhds (by norm_num))
  refine ⟨1/4+2*(72*B)^2,m^2,sq_pos_of_pos hm,?_⟩
  filter_upwards [h,ha,hp,hs,family_nonempty f] with k hk hka hkp hks hn
  obtain ⟨h,e,ψ,hh,g,hx,hw⟩ := hk
  obtain ⟨_,g₀⟩ := he k
  rw [D.hamiltonian] at g
  exact ⟨ψ,g.unit,window_certificate (D.invariant k) g₀ g hka hh hn hm hkp hx hw hks.le⟩

theorem window_iff_selected (D : Quadratic f) (he : RotationalEdges D E)
    (ha : ∀ᶠ k in atTop, 0 < D.a k) (hp : ∀ᶠ k in atTop, 1 ≤ f.sites k*p k)
    (ht : Tendsto p atTop (𝓝 0)) :
    SpinWindow D E p ↔ SelectedTarget f p :=
  ⟨fun h => (h.uniform he ha hp).selected ha hp,fun h => h.window he ha hp ht⟩

theorem selected_iff_uniform (D : Quadratic f) (he : RotationalEdges D E)
    (ha : ∀ᶠ k in atTop, 0 < D.a k) (hp : ∀ᶠ k in atTop, 1 ≤ f.sites k*p k)
    (ht : Tendsto p atTop (𝓝 0)) :
    SelectedTarget f p ↔ UniformTarget D p :=
  ⟨fun h => (h.window he ha hp ht).uniform he ha hp, fun h => h.selected ha hp⟩

end Squeezing.FieldGround
