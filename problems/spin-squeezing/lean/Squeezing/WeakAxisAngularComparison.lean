module

public import Squeezing.WeakAxisAngularBudget
public import Squeezing.WeakAxisMinimum

@[expose] public section

/-!
# Uniform comparison of the original spin observables at all times
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {g c h t a : ℝ} {v w : Space N}

namespace Angular
open Pairs GraphSpin GraphSpin.Angle GraphEnergy.Sharp
open GibbsSymmetry (mul_scalar scalar_mul)
open GraphEnergy.Gaussian.Balance (site_next site_injective)
open GraphEnergy.Gaussian.Balance.Packet
  (C C_commute C_star C_idem C_charge P_star P_C Ladders ladders)
local notation "chargeAt" => GraphEnergy.Gaussian.Balance.site
variable {W : Mat N} {i j k l r : ℕ} {H T K : Op N} {q : ℝ}


open GraphDynamics
open Velocity (translate)
open GraphCost (ideal ideal_symmetric ideal_charge)
open ProductEnergy (raising)
open Pairs.Filter (up down up_bound down_bound)
open Parity (allX)
local notation "D₁" => GraphDynamics.shifted N 1
local notation "V₀" => component Z W
local notation "Q₀" => jz N
variable {m d ρ γ : ℝ} {s : Ladders N} {U L : Op N}

variable (G : Graph K W γ d)
variable (p : Scale N m g d ρ)
variable (hgen : H = K + (g:ℂ) • component Z W)

local notation "A₀" => allowance d ρ

theorem approximation (s : Ladders N) (hn : 0 < N) (ht : ladder T) :
    ∃ L, direction s L ∧ ∀ y, ‖(T-L) y‖ ≤ 8*(‖D₁ y‖+‖(Q₀^2) y‖/N) := by
  rcases ht with rfl|rfl
  · exact ⟨up s,Or.inl rfl,up_bound s hn⟩
  exact ⟨down s,Or.inr rfl,down_bound s hn⟩

theorem Scale.errors {x : ℝ} (p : Scale N m g d ρ) (hx : N*x ≤ A₀*m^15) (t : ℝ) :
    2*N*x + 2*(96*radius m d ρ) + t*(2^28*g*d*A₀*m^3) ≤
      2^28*d*A₀*(m^15 + m^3*g*t) := by
  have hm := p.pos
  have ha := zero_lt_one.trans_le p.allowance_one
  rw [radius]
  linarith only [hx,mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.one (by decide : 7 ≤ 15))
    ha.le,le_mul_of_one_le_left (by positivity : 0 ≤ A₀*m^15) p.graph,
    show 0 ≤ A₀*m^15 by positivity]

include G p hgen in
/-- The only input state is the full polarized product. There is no
restriction to a particular total spin, energy or charge in the conclusion. -/
theorem Graph.comparison (ht : 0 ≤ t) (hT : ladder T) :
    ‖(translate H T t - translate (ideal N (2*γ*g)) T t) (plusX N)‖ ≤
      2^28*d*A₀*(m^15 + m^3*g*t) := by
  obtain ⟨B,E,he⟩ := HybridGibbs.eigenbasis H (G.hermitian hgen)
  obtain ⟨L,hL,ha⟩ := approximation (ladders p.npos) p.npos hT
  have hb (U : Op N) (hu : preserves H U) :
      let y := U (Shell.below B E (limit m) (plusX N))
      ‖(T-L) y‖ ≤ 96*radius m d ρ ∧ ‖ad (H-ideal N (2*γ*g)) L y‖ ≤ 2^28*g*d*A₀*m^3 :=
    ⟨G.readout p hgen he hu rfl T ha,G.current p hgen he hu rfl hL⟩
  exact (full_action (G.hermitian hgen) (G.charge hgen) ht hT hb).trans
    (p.errors (G.low_spectrum p hgen he).2 t)

open CubicTime (scale scale_cube size_pos)

def prefactor (d : ℝ) := 2^28*d^2*allowance d 1

theorem Scale.shear (p : Scale N m g d ρ) (hc : 1 ≤ d*γ) (ht : 0 ≤ t) :
    2^28*d*A₀*(m^15 + m^3*g*t) ≤
      prefactor d * (ρ/m^3) * m^18 * (1+(2*γ*g*t/2)/m^12) := by
  have hm := p.pos
  have hg := p.coupling
  have hd := p.dpos
  have ha := zero_lt_one.trans_le p.allowance_one
  have he : prefactor d * (ρ/m^3) * m^18 * (1+(2*γ*g*t/2)/m^12) =
      2^28*d*A₀*(d*m^15 + (d*γ)*(m^3*g*t)) := by
    simp only [prefactor,allowance,coefficient]
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (le_mul_of_one_le_left (by positivity) p.graph) (le_mul_of_one_le_left (by positivity) hc))
    (by positivity)

variable {n : ℕ}

theorem size_real (n : ℕ) : ((n+2:ℕ):ℝ) = particles n := by
  simp [particles]

theorem power_eq (hm : 0 < m) (hn : particles n = m^36) :
    Real.sqrt (particles n) = m^18 ∧ scale n = m^12 := by
  constructor
  · rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity : 0 < m^18),hn]
    ring
  have hs : 0 ≤ scale n := Real.rpow_nonneg (size_pos n).le _
  apply (pow_left_inj₀ hs (by positivity) (by decide : 3 ≠ 0)).mp
  rw [scale_cube,hn]
  ring

theorem Graph.action {K H : Op (n+2)} {W : Mat (n+2)} {T : Op (n+2)} (G : Graph K W γ d)
    (p : Scale (n+2) m g d ρ) (hgen : H = K + (g:ℂ) • component Z W)
    (hc : 1 ≤ d*γ) (ht : 0 ≤ t) (hT : ladder T) :
    ‖(translate H T t - translate (ideal (n+2) (2*γ*g)) T t) (plusX (n+2))‖ ≤
      prefactor d * (ρ/m^3) * Real.sqrt (particles n) * (1+(2*γ*g*t/2)/scale n) := by
  obtain ⟨h₁,h₂⟩ := power_eq p.pos ((size_real n).symm.trans p.size)
  rw [h₁,h₂]
  exact (G.comparison p hgen ht hT).trans (p.shear hc ht)

end Angular
end Squeezing.WeakAxis
