module

public import Squeezing.GraphEnergyConstrainedTemperature
public import Squeezing.GraphEnergyConstrainedResponse

@[expose] public section

/-!
# Energy-selected temperature and transverse order during unitary evolution
-/

noncomputable section
namespace Squeezing.GraphEnergy.Constrained
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT RotationSpectrum
open scoped InnerProductSpace

open ChargeLimit (avg)
open Finset

variable {N : ℕ} {w : Magnet N} {H σ : Op N} {β p : ℝ}

open GraphSpin.Sparse (centered Kernels restore_rows)
open Filter
open scoped Topology
variable {T U : Mat N} {J Jz δ C η m u r b L q ε : ℝ}

variable {n : ℕ → ℕ} {X Z : ∀ k, Mat (n k)} {ρ : ∀ k, Op (n k)}
variable (g : Network X Z J Jz δ C) (hp : Phase (β*J/2) m)

namespace Network

variable {s γ : ℕ → ℝ} {V : ∀ k, Op (n k)}
variable (f : ∀ k, (graph (X k) (Z k)).Frame)
include g

theorem match_spec (hr : Tendsto (fun k => |s k|) atTop (𝓝 p)) (hp : 0 < p) (hu : p < 1) :
    ∀ᶠ k in atTop, 0 < matchTemp (f k) (s k) ∧
      mean (ensemble (f k) (matchTemp (f k) (s k))) (graph (X k) (Z k)).H =
        mean (Mixed.state (n k) (s k) 0) (graph (X k) (Z k)).H := by
  filter_upwards [g.planar,g.hollow,g.growing.eventually (eventually_gt_atTop 0),
    hr.eventually_const_lt hp,hr.eventually_lt_const hu] with k hx hh hn hs ht
  exact matchTemp_spec _ hh.1 hh.2 (restore_rows hn hx).2 hn g.positive (abs_pos.mp hs) ht

include hp

theorem equilibrium_of_level (hr : Tendsto (fun k => |s k|) atTop (𝓝 (2*m)))
    (hs : ∀ᶠ k in atTop, ∃ d : Density (ρ k), FixedCharge (ρ k) ∧
      n k*spinEntropy |s k| ≤ d.entropy ∧
      mean (ρ k) (graph (X k) (Z k)).H ≤
        mean (Mixed.state (n k) (s k) 0) (graph (X k) (Z k)).H) :
    Equilibrium X Z ρ β J m := by
  intro ε hε
  filter_upwards [g.planar,g.hollow,g.growing.eventually (eventually_gt_atTop 0),
    hs,(product_objective hp hr).eventually_const_lt (sub_lt_self _ hε)] with k hx hh hn h ho
  obtain ⟨d,hc,hd,he⟩ := h
  refine ⟨d,hc,?_⟩
  rw [product_energy hh.1 hh.2 (restore_rows hn hx).2] at he
  linarith only [hd,mul_le_mul_of_nonneg_left he (g.beta_pos hp).le,
    mul_le_mul_of_nonneg_left ho.le (Nat.cast_nonneg (α:=ℝ) (n k))]

theorem orbit (hr : Tendsto (fun k => |s k|) atTop (𝓝 (2*m)))
    (hu : ∀ᶠ k in atTop, V k ∈ unitary (Op (n k)))
    (hq : ∀ᶠ k in atTop, Commute (V k) (jz (n k)))
    (hc : ∀ᶠ k in atTop, Commute (V k) (graph (X k) (Z k)).H) :
    Equilibrium X Z (fun k => evolve (V k) (Mixed.state (n k) (s k) 0)) β J m := by
  apply g.equilibrium_of_level hp hr
  filter_upwards [hp.product_interior hr,hu,hq,hc] with k hs hk hq' h
  obtain ⟨d,hd⟩ := orbit_entropy hk hs
  exact ⟨d,fun l => ChargeLimit.moved_profile hk hq' l _,hd.ge,(orbit_energy hk h _).le⟩

theorem matched (hr : Tendsto (fun k => |s k|) atTop (𝓝 (2*m)))
    (he : ∀ᶠ k in atTop, mean (ensemble (f k) (γ k)) (graph (X k) (Z k)).H =
      mean (Mixed.state (n k) (s k) 0) (graph (X k) (Z k)).H) :
    Equilibrium X Z (fun k => ensemble (f k) (γ k)) β J m := by
  apply g.equilibrium_of_level hp hr
  filter_upwards [hp.product_interior hr,he] with k hs hk
  exact ⟨density (f k) _,charge (f k) rfl _,entropy_floor (f k) rfl hs hk,hk.le⟩

omit g hp in
theorem colder {N : ℕ} {w : Magnet N} (f : w.Frame) (hq : w.Q = jz N) {a b : ℝ}
    (h : mean (ensemble f a) w.H/N < mean (ensemble f b) w.H/N) : b < a := by
  by_contra! hh
  exact h.not_ge (div_le_div_of_nonneg_right (energy_antitone f hq hh) (Nat.cast_nonneg _))

theorem temperature (hm : 0 < m)
    (he : Tendsto (fun k => mean (ensemble (f k) (γ k)) (graph (X k) (Z k)).H/n k)
      atTop (𝓝 (-J*m^2/2))) : Tendsto γ atTop (𝓝 β) := by
  have hJ := g.positive
  have hβ := g.beta_pos hp
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := exists_between (max_lt ha hβ)
    obtain ⟨hab,hb₀⟩ := max_lt_iff.mp hb
    obtain ⟨r,hr⟩ := phase_exists (half_pos (mul_pos hb₀ hJ))
    filter_upwards [he.eventually_lt (g.energy_limit hr f)
      (hr.energy_lt hp hJ hb' hm)] with k hk
    exact hab.trans (colder _ rfl hk)
  intro b hb
  obtain ⟨r,hr⟩ := phase_exists (half_pos (mul_pos (hβ.trans hb) hJ))
  have hu := hr.ordered_iff.mpr ((hp.ordered_iff.mp hm).trans
    (by linarith only [mul_lt_mul_of_pos_right hb hJ]))
  filter_upwards [(g.energy_limit hr f).eventually_lt he
    (hp.energy_lt hr hJ hb hu)] with k hk
  exact colder _ rfl hk

omit hp in
theorem selected (hr : Tendsto (fun k => |s k|) atTop (𝓝 p)) (hp : 0 < p) (hu : p < 1) :
    Tendsto (fun k => matchTemp (f k) (s k)) atTop (𝓝 (inverseTemp J p)) ∧
    Tendsto (fun k => mean (ensemble (f k) (matchTemp (f k) (s k)))
      (HybridGibbs.planar (n k))/(n k:ℝ)^2) atTop (𝓝 ((p/2)^2)) := by
  have hphase := inverseTemp_phase g.positive hp hu
  have h := g.matched hphase f (s:=s) (γ:=fun k => matchTemp (f k) (s k))
    (by simpa only [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hr)
    ((g.match_spec f hr hp hu).mono fun _ hk => hk.2)
  exact ⟨g.temperature hphase f (half_pos hp) (h.energy_limit g hphase),
    h.planar_limit g hphase⟩

end Network


end Squeezing.GraphEnergy.Constrained
