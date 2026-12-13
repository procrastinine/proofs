module

public import Squeezing.GraphEnergyConstrainedLimit

@[expose] public section

/-!
# Transverse order and energy for states near the constrained pressure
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

/-- The energy and entropy need only reach the constrained pressure
per site in the limit. -/
def Equilibrium (X Z : ∀ k, Mat (n k)) (ρ : ∀ k, Op (n k)) (β J m : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∃ d : Density (ρ k), FixedCharge (ρ k) ∧
    n k*(Layer.Thermal.pressure (β*J/2) m - ε) ≤
      d.entropy - β*mean (ρ k) (graph (X k) (Z k)).H

namespace Equilibrium

variable (h : Equilibrium X Z ρ β J m)
include h g

theorem probe (hs : Support (β*J/2) (r*J+b) q) (hr : 0 ≤ r)
    (hb : -r*δ ≤ b) (hL : 0 < r*J+b) (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      (β-2*r)*(mean (ρ k) (graph (X k) (Z k)).H/n k) +
      b*(mean (ρ k) (planar (n k))/(n k:ℝ)^2) ≤
        q-Layer.Thermal.pressure (β*J/2) m+ε := by
  filter_upwards [h _ (half_pos hε),g.constrained_ceiling hs hr hb hL (half_pos hε),
    g.sizes.eventually (eventually_gt_atTop 0)] with k hl hu hn
  obtain ⟨d,hc,hd⟩ := hl
  have hh := hu _ d hc
  rw [←mul_div_assoc,←mul_div_assoc,sq,←div_div,←add_div,div_le_iff₀ hn]
  rw [div_mul_eq_mul_div] at hh
  linarith only [hh,hd]

include hp

theorem planar_limit :
    Tendsto (fun k => mean (ρ k) (planar (n k))/(n k:ℝ)^2) atTop (𝓝 (m^2)) := by
  have hr := half_pos (g.beta_pos hp)
  apply hp.response (lt_min (half_pos hp.positive) (mul_pos hr g.gap))
  intro t ht q hs ε hε
  have hs' : Support (β*J/2) (β/2*J+t) q := by rw [div_mul_eq_mul_div]; exact hs
  have ht' := (abs_le.mp ht).1
  have hx : -(β/2)*δ ≤ t := by linarith only [ht',min_le_right (β*J/2/2) (β/2*δ)]
  have hl : 0 < β/2*J+t := by
    linarith only [hp.positive,ht',min_le_left (β*J/2/2) (β/2*δ)]
  filter_upwards [h.probe g hs' hr.le hx hl hε] with k hk
  simpa only [show β-2*(β/2)=0 by ring,zero_mul,zero_add] using hk

theorem energy_limit :
    Tendsto (fun k => mean (ρ k) (graph (X k) (Z k)).H/n k)
      atTop (𝓝 (-J*m^2/2)) := by
  have hJ := g.positive
  suffices hh : Tendsto (fun k => (-2/J)*(mean (ρ k) (graph (X k) (Z k)).H/n k))
      atTop (𝓝 (m^2)) by
    simpa only [←mul_assoc,show -J/2*(-2/J)=1 by field_simp,one_mul,show -J/2*m^2 = -J*m^2/2 by ring]
      using hh.const_mul (-J/2)
  apply hp.response (half_pos hp.positive)
  intro t ht q hs ε hε
  let a := (β*J/2+t)/J
  have hn : 0 < β*J/2+t := by linarith only [hp.positive,(abs_le.mp ht).1]
  have ha : 0 < a := div_pos hn hJ
  have he : a*J+0 = β*J/2+t := by rw [add_zero,div_mul_cancel₀ _ hJ.ne']
  have hs' : Support (β*J/2) (a*J+0) q := by rw [he]; exact hs
  filter_upwards [h.probe g hs' ha.le (neg_product ha.le g.gap.le)
    (he.symm ▸ hn) hε] with k hk
  rw [zero_mul,add_zero] at hk
  apply le_trans _ hk
  apply le_of_eq
  rw [←mul_assoc]
  congr 1
  unfold a
  field_simp
  ring

end Equilibrium

namespace Network

include g hp

theorem equilibrium (f : ∀ k, (graph (X k) (Z k)).Frame) :
    Equilibrium X Z (fun k => ensemble (f k) β) β J m := by
  intro ε hε
  filter_upwards [g.lower hp] with k hk
  refine ⟨density (f k) β,charge (f k) rfl β,?_⟩
  rw [←identity (f k) rfl]
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ hε.le) (Nat.cast_nonneg _)).trans (hk _)

theorem planar_limit (f : ∀ k, (graph (X k) (Z k)).Frame) :
    Tendsto (fun k => mean (ensemble (f k) β) (HybridGibbs.planar (n k))/(n k:ℝ)^2)
      atTop (𝓝 (m^2)) :=
  (g.equilibrium hp f).planar_limit g hp

theorem energy_limit (f : ∀ k, (graph (X k) (Z k)).Frame) :
    Tendsto (fun k => mean (ensemble (f k) β) (graph (X k) (Z k)).H/n k)
      atTop (𝓝 (-J*m^2/2)) :=
  (g.equilibrium hp f).energy_limit g hp

theorem entropy_limit (f : ∀ k, (graph (X k) (Z k)).Frame) :
    Tendsto (fun k => (density (f k) β).entropy/n k)
      atTop (𝓝 (spinEntropy (2*m))) := by
  have hh := (g.pressure_limit hp f).add ((g.energy_limit hp f).const_mul β)
  rw [←hp.entropy_eq,show spinEntropy (2*m)+β*J/2*m^2+β*(-J*m^2/2) =
    spinEntropy (2*m) by ring] at hh
  simp only [identity (f _) (show (graph (X _) (Z _)).Q = jz _ from rfl),
    ←mul_div_assoc,←add_div,sub_add_cancel] at hh
  exact hh

end Network


end Squeezing.GraphEnergy.Constrained
