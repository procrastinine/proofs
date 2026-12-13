module

public import Squeezing.FieldGroundStiff

@[expose] public section

/-!
# Equivalence of low-energy order and Heisenberg spin squeezing

Two correspondences hold in growing spin systems. With bounded rms charge
and an extensive double commutator, order in a definite charge sector is
equivalent to a squeezed state with extensive mean in the same low-energy
regime. With axial stiffness one can discard the charge restriction and
realize the squeezing in every ground vector at a suitable field of order
one over volume squared. Neither result prescribes a free quench or an
adiabatic time.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Conjecture Filter
open scoped Topology

variable {f : Family} {E : ℕ → ℝ} {K κ d : ℝ}

/-- The energy origins are the exact zero-field spectral edges. -/
def Edges (f : Family) (E : ℕ → ℝ) : Prop :=
  ∀ k, ∃ v, Ground (f.H k) (E k) v

/-- Control of the uniformly weighted order fluctuation, automatic under
the support and norm hypotheses of TowerEnergy.extensive. -/
def Extensive (f : Family) (K : ℝ) : Prop :=
  ∀ᶠ k in atTop, ‖comm (jx (f.sites k)) (comm (f.H k) (jx (f.sites k)))‖ ≤ K*f.sites k

def StiffFamily (f : Family) (E : ℕ → ℝ) (κ d : ℝ) : Prop :=
  ∀ᶠ k in atTop, Stiff (f.H k) (E k) κ d

/-- Definite charge of bounded magnitude and order in the plane. -/
def SectorFamily (f : Family) (E : ℕ → ℝ) : Prop :=
  ∃ C R a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, SectorOrder (f.H k) (E k) C R a

/-- Macroscopic X mean, bounded rms charge, squared Wineland cost O(1/N). -/
def SqueezedFamily (f : Family) (E : ℕ → ℝ) : Prop :=
  ∃ C R m B : ℝ, 0 < m ∧ 0 ≤ B ∧
    ∀ᶠ k in atTop, WindowSqueezing (f.H k) (E k) C R m B

/-- Order in some state of excess mean energy O(1/N), with no explicit
charge or invariance hypothesis. -/
def LowEnergyOrder (f : Family) (E : ℕ → ℝ) : Prop :=
  ∃ C a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, ∃ v : Space (f.sites k), ‖v‖ = 1 ∧
    (f.sites k : ℝ) * (expval (f.H k) v - E k) ≤ C ∧
    a * (f.sites k : ℝ)^2 ≤ ‖jx (f.sites k) v‖^2

/-- At a fixed multiple of the inverse volume squared, every ground
vector has extensive magnetization and Heisenberg scaling. -/
def FieldSqueezing (f : Family) : Prop :=
  ∃ A m B : ℝ, 0 < A ∧ 0 < m ∧ 0 ≤ B ∧ ∀ᶠ k in atTop,
    ∀ (e : ℝ) (ψ : Space (f.sites k)), Ground (probe (f.H k) A) e ψ →
      m * f.sites k ≤ expval (jx (f.sites k)) ψ ∧
      squeezeWitness ψ (B / f.sites k)

theorem family_hermitian (f : Family) (k : ℕ) : (f.H k).toLinearMap.IsSymmetric :=
  fun v w => f.hermitian k v w

theorem family_nonempty (f : Family) : ∀ᶠ k in atTop, 0 < (f.sites k : ℝ) := by
  filter_upwards [f.growing.eventually (eventually_gt_atTop 0)] with k hk
  exact_mod_cast hk

theorem SectorFamily.squeeze (hw : SectorFamily f E)
    (hc : chargeInvariant f) (he : Edges f E) (hlocal : Extensive f K) :
    SqueezedFamily f E := by
  obtain ⟨C,R,a,ha,hw⟩ := hw
  refine ⟨filteredExcess C K a, R+1, Real.sqrt a, tiltCost (Real.sqrt a) (R+1),
    Real.sqrt_pos.mpr ha, by unfold tiltCost; positivity, ?_⟩
  filter_upwards [family_nonempty f,hw,hlocal] with k hn h hk
  obtain ⟨_,g⟩ := he k
  exact h.squeeze (family_hermitian f k) (hc k) g.minimum hk hn ha

theorem SqueezedFamily.order (hw : SqueezedFamily f E)
    (hc : chargeInvariant f) (he : Edges f E) : SectorFamily f E := by
  obtain ⟨C,R,m,B,hm,_,hw⟩ := hw
  refine ⟨budget C R (m^2), Real.sqrt (budget C R (m^2)), m^2/4, by positivity, ?_⟩
  filter_upwards [family_nonempty f, hw] with k hn h
  obtain ⟨_,g⟩ := he k
  exact h.order (family_hermitian f k) (hc k) g.minimum hn hm

/-- Equivalence within the low-energy regime with bounded rms charge. -/
theorem sector_iff_squeezing (hc : chargeInvariant f) (he : Edges f E)
    (hlocal : Extensive f K) : SectorFamily f E ↔ SqueezedFamily f E :=
  ⟨fun hw => hw.squeeze hc he hlocal, fun hw => hw.order hc he⟩

theorem LowEnergyOrder.sector (hw : LowEnergyOrder f E)
    (hc : chargeInvariant f) (he : Edges f E) (hstiff : StiffFamily f E κ d)
    (hk : 0 < κ) : SectorFamily f E := by
  obtain ⟨C,a,ha,hw⟩ := hw
  let R := Real.sqrt ((C+d)/κ)
  refine ⟨budget C R a, Real.sqrt (budget C R a), a/4, by positivity, ?_⟩
  filter_upwards [family_nonempty f, hw, hstiff] with k hn h hs
  obtain ⟨v,hv,he',hx⟩ := h
  obtain ⟨_,g⟩ := he k
  exact (hs.window hk hv he').extract (family_hermitian f k) (hc k) g.minimum hn ha hx

theorem SqueezedFamily.field (hw : SqueezedFamily f E)
    (he : Edges f E) (hstiff : StiffFamily f E κ d) (hk : 0 < κ) :
    FieldSqueezing f := by
  obtain ⟨C,R,m,B,hm,_,hw⟩ := hw
  let A := (2*|C|+1)/m
  have hA : 0 < A := by dsimp [A]; positivity
  have hstrong : 2*C ≤ A*m := by
    rw [show A*m = 2*|C|+1 from div_mul_cancel₀ _ hm.ne']
    linarith [le_abs_self C]
  refine ⟨A, m/2, tiltCost (m/2) (Real.sqrt ((A+d)/κ)), hA, by positivity,
    by unfold tiltCost; positivity, ?_⟩
  filter_upwards [family_nonempty f, hw, hstiff] with k hn h hs
  obtain ⟨_,g₀⟩ := he k
  obtain ⟨v,hv,hx,_⟩ := h
  intro e ψ g
  obtain ⟨h1,_,h3⟩ := hs.probe_squeezing hk hn hA hm g g₀ hv.unit hv.excess hx hstrong
  exact ⟨h1,h3⟩

theorem FieldSqueezing.order (hw : FieldSqueezing f) (he : Edges f E) : LowEnergyOrder f E := by
  obtain ⟨A,m,B,hA,hm,_,hw⟩ := hw
  refine ⟨A,m^2,sq_pos_of_pos hm,?_⟩
  filter_upwards [family_nonempty f, hw] with k hn h
  obtain ⟨_,g₀⟩ := he k
  obtain ⟨e,ψ,g⟩ := ground_exists (probe_symmetric (family_hermitian f k) A)
  have hx := (h e ψ g).1
  refine ⟨ψ,g.unit,probe_energy hn hA g g₀,?_⟩
  rw [←mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    (hx.trans ((le_abs_self _).trans (mean_le_norm _ g.unit))) _

/-- Under axial stiffness, low-energy order is equivalent to macroscopic
polarization and Heisenberg spin squeezing in the selected ground state. -/
theorem order_iff_field (hc : chargeInvariant f) (he : Edges f E)
    (hlocal : Extensive f K) (hstiff : StiffFamily f E κ d) (hk : 0 < κ) :
    LowEnergyOrder f E ↔ FieldSqueezing f :=
  ⟨fun h => ((h.sector hc he hstiff hk).squeeze hc he hlocal).field he hstiff hk,
    fun h => h.order he⟩

end Squeezing.FieldGround
