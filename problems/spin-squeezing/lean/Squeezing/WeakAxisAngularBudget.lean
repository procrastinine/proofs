module

public import Squeezing.WeakAxisAngularGraph

@[expose] public section

/-!
# Using the conserved spectral distribution to control the angular current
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

variable {ι : Type*} [Fintype ι] {B : OrthonormalBasis ι ℂ (Space N)}
  {E : ι → ℝ}
variable (he : ∀ i, H (B i) = (E i:ℂ) • B i) (hu : preserves H U)
  (hv : v = U (Shell.below B E (limit m) (plusX N)))
local notation "A₀" => allowance d ρ

namespace Scale
include p

theorem mixed {x : ℝ} (hx : x^2 ≤ 5*expval D₁ v*‖D₁ v‖)
    (he : expval D₁ v ≤ 2*A₀*m^2) (hd : ‖D₁ v‖ ≤ 10*radius m d ρ) :
    x ≤ 10*A₀*m^5 := by
  have hm := p.pos
  have ha := zero_lt_one.trans_le p.allowance_one
  apply le_of_sq_le_sq _ (by positivity)
  refine hx.trans ((mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 5))
    hd (norm_nonneg _) (by positivity)).trans ?_)
  rw [radius]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.one (by decide : 9 ≤ 10))
    (sq_nonneg A₀)]

theorem first_term (hh : amplitude W ≤ 2*d) (he : expval D₁ v ≤ 2*A₀*m^2)
    (hQ : expval D₁ (Q₀ v)/N ≤ 10*A₀*m^5) :
    amplitude W^2 * (expval D₁ v + expval D₁ (Q₀ v)/N) ≤ 48*d^2*A₀^2*m^6 := by
  have hm := p.pos
  have ha := zero_lt_one.trans_le p.allowance_one
  have hb : expval D₁ v + expval D₁ (Q₀ v)/N ≤ 12*A₀*m^5 := by
    linarith only [he,hQ,mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.one (by decide : 2 ≤ 5))
      ha.le]
  have hr := mul_le_mul_of_nonneg_left hb (sq_nonneg (amplitude W))
  refine hr.trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans (amp_one _)) hh 2) (by positivity)).trans ?_)
  have hx := mul_le_mul (le_self_pow₀ p.allowance_one (by decide : 2 ≠ 0))
    (pow_le_pow_right₀ p.one (by decide : 5 ≤ 6)) (by positivity) (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg d)]

theorem higher_terms
    (he : expval K (D₁ v) ≤ 720*limit m*(radius m d ρ)^2)
    (hc : expval D₁ (D₁ v) ≤ 820*(8*(N:ℝ)^2*d)*limit m*(radius m d ρ)^2) :
    expval D₁ (D₁ v)/N+N*d*expval K (D₁ v) ≤ 7280*d^2*A₀^2*m^6 := by
  have hm := p.pos
  have hd := p.dpos
  refine (add_le_add (div_le_div_of_nonneg_right hc (by positivity))
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (N:ℝ)*d))).trans ?_
  rw [p.size,limit,radius]
  have hs : 820*(8*(m^36)^2*d)*(1/m^44)*(A₀*m^7)^2/m^36 +
      m^36*d*(720*(1/m^44)*(A₀*m^7)^2) = 7280*d*A₀^2*m^6 := by
    field_simp
    ring
  rw [hs]
  gcongr
  exact le_self_pow₀ p.graph (by decide)

theorem charge_terms (hc : ‖(Q₀^4) v‖^2 ≤ 24*(N:ℝ)^4) :
    ‖(Q₀^4) v‖^2/(N:ℝ)^4 ≤ 24*d^2*A₀^2*m^6 := by
  have := p.npos
  have hh := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=2) p.graph)
      (one_le_pow₀ (n:=2) p.allowance_one)) (one_le_pow₀ (n:=6) p.one)
  linarith only [hh,(div_le_iff₀ (by positivity : 0 < (N:ℝ)^4)).mpr hc]

end Scale

namespace Graph
include G p hgen he hu hv

theorem cost :
    budget (centered W γ) K d v ≤ 2^13*d^2*A₀^2*m^6 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := G.projected p hgen he hu hv
  have hm := Pairs.Moment.projected_mixed he (G.charge hgen) hu.1 hu.2.2 hv
  have hc : ‖(Q₀^4) v‖^2 ≤ 24*(N:ℝ)^4 := by
    simpa [Nat.factorial] using Pairs.Moment.projected_charge he (G.charge hgen) hu.1 hu.2.2 hv 4
  rw [budget]
  linarith only [p.first_term (G.amp p.npos) h₁ (p.mixed hm h₁ h₂),p.higher_terms h₃ h₄,
    p.charge_terms hc,show 0 ≤ d^2*A₀^2*m^6 by positivity]

theorem current (ht : direction s T) :
    ‖ad (H-ideal N (2*γ*g)) T v‖ ≤ 2^28*g*d*A₀*m^3 := by
  obtain ⟨_,π,hc⟩ := G.path
  have hx := total_current π s (centered_regular G.regular G.abs_row)
    (centered_symm G.interchange γ) p.size_bound G.rotation
    (fun y => (le_add_of_nonneg_right (energy_nn W y)).trans (hc y)) ht v
  have := p.pos
  have := p.dpos
  have := p.coupling
  have := zero_lt_one.trans_le p.allowance_one
  have hb : ‖ad (component Z (centered W γ)) T v‖ ≤ 2^27*d*A₀*m^3 := by
    apply le_of_sq_le_sq _ (by positivity)
    exact hx.trans ((mul_le_mul_of_nonneg_left (G.cost p hgen he hu hv)
      (by norm_num : (0:ℝ) ≤ 2^41)).trans_eq (by ring))
  rw [remainder_commutator s p.npos G.rotation ht hgen,smul_apply,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*g)]
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*g)).trans_eq (by ring)

theorem readout (T : Op N) (hT :
    ∀ y, ‖(T-L) y‖ ≤ 8*(‖D₁ y‖+‖(Q₀^2) y‖/N)) :
    ‖(T-L) v‖ ≤ 96*radius m d ρ := by
  have hn := p.npos
  have hc : ‖(Q₀^2) v‖^2 ≤ 2*(N:ℝ)^2 := by
    simpa [Nat.factorial] using Pairs.Moment.projected_charge he (G.charge hgen) hu.1 hu.2.2 hv 2
  have hh : ‖(Q₀^2) v‖/N ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hc,sq_nonneg (N:ℝ)]
  linarith only [hT v,hh,(G.projected p hgen he hu hv).2.1,p.radius_one]

end Graph

end Angular
end Squeezing.WeakAxis
