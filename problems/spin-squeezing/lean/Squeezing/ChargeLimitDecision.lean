module

public import Squeezing.ChargeLimitNecessity

@[expose] public section

/-!
# Equivalence of the charge-phase and unrestricted polarization thresholds
-/

noncomputable section
namespace Squeezing.ChargeLimit
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity hiding prepared
open Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
open GibbsSymmetry Exchange FieldRotation HybridProduct SignedReadout ThermalTail SpinBath OAT
open Filter
open scoped Topology
variable {N : ℕ} {σ L R A B G T U F H : Op N} {p x h s t b z C u v q : ℝ}

variable {a c r l ε : ℝ}
open Axial (profile profile_apply profile_symmetric)
open DiffuseSpin (detector)
variable {n : ℕ → ℕ} {w q' : ℕ → ℝ} {V : ∀ i, Op (n i)} {f : ℕ → ℝ → ℝ}

theorem usable (h : Above n w) (hn : Tendsto n atTop atTop)
    (hp : ∀ᶠ i in atTop, 0 < w i ∧ w i ≤ 1) :
    Tendsto (fun i => (n i:ℝ)*w i^2) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ h
  have hl : Tendsto (fun i => Real.log (n i)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  filter_upwards [hl.eventually (eventually_ge_atTop 1),hp] with i hi hw
  have hh : w i^2 ≤ 1 := by simpa using pow_le_pow_left₀ hw.1.le hw.2 2
  have hs : w i^4 ≤ w i^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,sq]
    exact mul_le_of_le_one_right (sq_nonneg _) hh
  exact (div_le_self (by positivity) hi).trans (mul_le_mul_of_nonneg_left hs (by positivity))

/-- The same physical spin axis acts on the entire mixed product. The
energy need not depend on any quantum number other than the charge. -/
theorem sufficiency (h : Above n w) (hn : Tendsto n atTop atTop)
    (hp : ∀ᶠ i in atTop, 0 < w i ∧ w i ≤ 1) (hε : 0 < ε) :
    ∃ f : ℕ → ℝ → ℝ, (∀ i x, f i (-x) = f i x) ∧
      (∀ᶠ i in atTop, w i*(1-ε) ≤ magnetization (shaped (n i) (f i) (w i))) ∧
      Vanishing (fun i => shaped (n i) (f i) (w i)) := by
  obtain ⟨b,hb⟩ := achieve (by norm_num : (2:ℝ) < 3) hε
  let q (i : ℕ) := 3*(n i*w i^4 / Real.log (n i))⁻¹
  have he (i : ℕ) : ∃ f : ℝ → ℝ, (∀ x, f (-x) = f x) ∧
      ((0 < w i ∧ w i ≤ 1) → 2 ≤ n i → b ≤ n i*w i^2 →
        w i*(1-ε) ≤ magnetization (shaped (n i) f (w i)) ∧
        Witness (shaped (n i) f (w i)) (q i)) := by
    by_cases ht : (0 < w i ∧ w i ≤ 1) ∧ 2 ≤ n i ∧ b ≤ n i*w i^2
    · obtain ⟨⟨hi,hi'⟩,hs,hl⟩ := ht
      obtain ⟨f,hf,hm,hw⟩ := hb hi hi' hs hl
      refine ⟨f,hf,fun _ _ _ => ⟨hm,hw.mono ?_⟩⟩
      have hp' : 0 < (n i:ℝ) := by exact_mod_cast (show 0 < n i by omega)
      have hh : (n i:ℝ)*w i^2 ≤ n i := mul_le_of_le_one_right hp'.le
        (by simpa using pow_le_pow_left₀ hi.le hi' 2)
      rw [show q i = 3 * Real.log (n i) / (n i*w i^4) by dsimp only [q]; rw [inv_div,mul_div_assoc]]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hh) (by norm_num))
        (by positivity)
    exact ⟨fun _ => 0,fun _ => rfl,fun h₁ h₂ h₃ => (ht ⟨h₁,h₂,h₃⟩).elim⟩
  choose f hf hf' using he
  have hh := (hp.and ((hn.eventually (eventually_ge_atTop 2)).and
    ((usable h hn hp).eventually (eventually_ge_atTop b)))).mono
    (fun i hi => hf' i hi.1 hi.2.1 hi.2.2)
  refine ⟨f,hf,hh.mono fun _ hi => hi.1,q,?_,hh.mono fun _ hi => hi.2⟩
  unfold Above at h
  simpa only [mul_zero,Pi.inv_apply,q] using h.inv_tendsto_atTop.const_mul 3

def Attainable (n : ℕ → ℕ) (w : ℕ → ℝ) :=
  ∃ V : ∀ i, Op (n i), (∀ i, V i ∈ unitary (Op (n i)) ∧ Commute (V i) (jz (n i))) ∧
    Vanishing (fun i => evolve (V i) (Mixed.state (n i) (w i) 0))

def ByCharge (n : ℕ → ℕ) (w : ℕ → ℝ) :=
  ∃ f : ℕ → ℝ → ℝ, (∀ i x, f i (-x) = f i x) ∧
    Vanishing (fun i => shaped (n i) (f i) (w i))

theorem by_charge (h : ByCharge n w) :
    Attainable n w := by
  obtain ⟨f,hf,hw⟩ := h
  exact ⟨fun i => propagator (profile (n i) (f i)) 1,
    fun i => ⟨propagator_unitary (profile_symmetric _ _) _,
      propagator_commutes (Axial.profile_charge _ _) _⟩,hw⟩

theorem attainable_iff (hn : Tendsto n atTop atTop)
    (hp : ∀ᶠ i in atTop, 0 < w i ∧ w i ≤ 1) :
    Attainable n w ↔ Above n w := by
  constructor
  · rintro ⟨V,hV,hw⟩
    exact necessity hn hp (Eventually.of_forall hV) hw
  intro h
  obtain ⟨f,hf,_,hw⟩ := sufficiency h hn hp zero_lt_one
  exact by_charge ⟨f,hf,hw⟩

theorem charge_iff (hn : Tendsto n atTop atTop)
    (hp : ∀ᶠ i in atTop, 0 < w i ∧ w i ≤ 1) :
    ByCharge n w ↔ Above n w := by
  refine ⟨fun h => (attainable_iff hn hp).mp (by_charge h),?_⟩
  intro h
  obtain ⟨f,hf,_,hw⟩ := sufficiency h hn hp zero_lt_one
  exact ⟨f,hf,hw⟩

end Squeezing.ChargeLimit
