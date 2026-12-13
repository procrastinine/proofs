module

public import Squeezing.DiffuseProtocol
public import Squeezing.GraphEnergyTorusMarginal

@[expose] public section

/-!
# Equilibrium order and metrological gain at the matched product energy
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}
open MixedNoise GraphEnergy.Thermal
variable {B : Op N}
variable {n : ℕ → ℕ} {ρ : ∀ i, Op (n i)} {r s e : ℕ → ℝ}
open GraphDynamics GraphEnergy.MeanField
variable {P : ∀ i, Mat (n i)} {c Jz β : ℝ}

/-- A single choice of times has vanishing cost and a nonzero limiting
signal on at least a subsequence. No time restriction is made here. -/
def SignalGain {n : ℕ → ℕ} (H : ∀ i, Op (n i)) (r : ℕ → ℝ) : Prop :=
  ∃ t : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ t i) ∧
    Vanishing (fun i => output (H i) (r i) (t i)) ∧
    ∃ δ > 0, ∃ᶠ i in atTop, δ ≤ |magnetization (output (H i) (r i) (t i))|

theorem Protocol.signal {H : ∀ i, Op (n i)} {t : ℕ → ℝ} {d : ℝ}
    (h : Protocol H r t p d) : SignalGain H r := by
  have ht := h.growing.eventually (eventually_ge_atTop 0)
  have hp := half_pos h.positive
  refine ⟨t,ht,h.gain,p/2,hp,Eventually.frequently ?_⟩
  filter_upwards [ht,h.retained _ hp] with i hi hu
  apply le_trans _ (le_abs_self _)
  linarith only [(abs_le.mp (hu _ ⟨hi,le_rfl⟩)).1]

theorem matched_protocol (g : Diffuse P c) (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J)
    (he : Matched P J Jz β r) (hl : ∀ᶠ i in atTop, 0 ≤ r i)
    (hu : ∀ᶠ i in atTop, r i ≤ 1) (ht : 4 < β*J) :
    ∃ m, Phase (β*J/2) m ∧
      Protocol (fun i => xxz 0 J Jz (P i)) r (fun i => sampleTime (P i) J Jz) (2*m) (J-Jz) := by
  obtain ⟨m,hm⟩ := phase_exists (show 0 < β*J/2 by linarith only [ht])
  have hp := hm.ordered_iff.mpr (by linarith only [ht])
  refine ⟨m,hm,protocol g hj.ne (by positivity) ?_ hu⟩
  apply (g.matched_magnitude hm hβ hz hj he).congr'
  filter_upwards [hl] with i hi
  exact abs_of_nonneg hi

theorem matched_signal_iff (g : Diffuse P c) (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J)
    (he : Matched P J Jz β r) (hl : ∀ᶠ i in atTop, 0 ≤ r i)
    (hu : ∀ᶠ i in atTop, r i ≤ 1) :
    SignalGain (fun i => xxz 0 J Jz (P i)) r ↔ 4 < β*J := by
  constructor
  · rintro ⟨t,_,_,δ,hδ,h⟩
    exact g.signal_requires_order hβ hz hj he (U:=fun i => propagator
      (xxz 0 J Jz (P i)) (t i))
      (Eventually.of_forall fun _ => propagator_unitary (ferro_symm _ _ _) _) hδ h
  intro ht
  obtain ⟨_,_,hq⟩ := matched_protocol g hβ hz hj he hl hu ht
  exact hq.signal

theorem matched_exists (g : Diffuse P c) (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) :
    ∃ r, Matched P J Jz β r ∧ (∀ i, 0 ≤ r i) ∧ (∀ i, r i < 1) := by
  obtain ⟨m,hm⟩ := phase_exists (half_pos (mul_pos hβ (hz.trans_lt hj)))
  refine ⟨fun _ => 2*m,g.product_match hm hβ hz hj.le,fun _ => ?_,fun _ => ?_⟩
  · linarith only [hm.bounds.1]
  linarith only [hm.bounds.2]

section
variable {f : Conjecture.Family} {T S : ∀ i, Mat (f.sites i)} {C M : ℕ → ℝ}

theorem correspondence (g : WeakGap T S C M)
    (hH : ∀ i, f.H i = xxz 0 J Jz (T i)) (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J)
    (he : Matched T J Jz β r) (hl : ∀ᶠ i in atTop, 0 ≤ r i)
    (hu : ∀ᶠ i in atTop, r i ≤ 1) :
    ordered f β ↔ SignalGain f.H r := by
  rw [g.ordered_iff hH hβ hz hj,funext hH]
  exact (matched_signal_iff g.diffuse hβ hz hj he hl hu).symm

theorem correspondence_fixed (g : Diffuse T c) (hc : 0 < c)
    (hH : ∀ i, f.H i = xxz 0 J Jz (T i)) (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J)
    (he : Matched T J Jz β r) (hl : ∀ᶠ i in atTop, 0 ≤ r i)
    (hu : ∀ᶠ i in atTop, r i ≤ 1) :
    ordered f β ↔ SignalGain f.H r := by
  rw [g.ordered_iff hH hc hβ hz hj,funext hH]
  exact (matched_signal_iff g hβ hz hj he hl hu).symm
end

open GraphEnergy.Torus

theorem powers_correspondence {d : ℕ} {α : ℝ} (hd : 0 < d) (ha : 0 ≤ α) (hb : α ≤ d)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J)
    (he : Matched (n:=fun i => extra d i+2) (fun i => profile (label hd i) α) J Jz β r)
    (hl : ∀ᶠ i in atTop, 0 ≤ r i) (hu : ∀ᶠ i in atTop, r i ≤ 1) :
    ordered (series hd α J Jz) β ↔ SignalGain (power hd α J Jz) r := by
  obtain ⟨_,_,_,g⟩ := weak_gap (label hd) (extra_top hd) hd ha hb
  exact correspondence (f:=series hd α J Jz) (T:=fun i => profile (label hd i) α)
    g (J:=J) (Jz:=Jz) (fun _ => rfl) hβ hz hj he hl hu

end Squeezing.DiffuseSpin
