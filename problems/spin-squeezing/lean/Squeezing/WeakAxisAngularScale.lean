module

public import Squeezing.WeakAxisAngularDuhamel

@[expose] public section

/-!
# A choice of energy cutoff for the first minimum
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


variable {m d ρ F : ℝ}


/-- The power of 36 makes the cutoff and time scales integer powers of m.
The bound ρ can be chosen equal to 1 + N²g. -/
structure Scale (N : ℕ) (m g d ρ : ℝ) : Prop where
  size : (N:ℝ) = m^36
  one : 1 ≤ m
  graph : 1 ≤ d
  large : 256*d^2 ≤ m
  coupling : 0 < g
  row : 1 ≤ ρ
  bound : g*m^72 ≤ ρ
  small : ρ ≤ m^3

def coefficient (d ρ : ℝ) := 256*d^2*ρ
def allowance (d ρ : ℝ) := 8*d*coefficient d ρ
def limit (m : ℝ) := 1/m^44
def width (m d ρ : ℝ) := coefficient d ρ/m^65
def radius (m d ρ : ℝ) := allowance d ρ*m^7

namespace Scale
variable (p : Scale N m g d ρ)
include p

theorem pos : 0 < m := zero_lt_one.trans_le p.one
theorem dpos : 0 < d := zero_lt_one.trans_le p.graph
theorem ρpos : 0 < ρ := zero_lt_one.trans_le p.row
theorem hp : 0 < limit m := by
  have := p.pos
  unfold limit
  positivity
theorem mlarge : 256 ≤ m := by nlinarith only [p.large,p.graph]
theorem size_bound : 32 ≤ N := by
  have hn : (32:ℝ) ≤ N := by
    rw [p.size]
    exact (show (32:ℝ) ≤ m by linarith [p.mlarge]).trans (le_self_pow₀ p.one (by decide))
  exact_mod_cast hn
theorem npos : 0 < N := lt_of_lt_of_le (by decide) p.size_bound

theorem coefficient_one : 1 ≤ coefficient d ρ := by
  unfold coefficient
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ p.graph)) p.row

theorem coefficient_small : coefficient d ρ ≤ m^4 := by
  unfold coefficient
  refine (mul_le_mul p.large p.small p.ρpos.le p.pos.le).trans_eq ?_
  ring

theorem allowance_one : 1 ≤ allowance d ρ := by
  unfold allowance
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) p.graph) p.coefficient_one

theorem radius_one : 1 ≤ radius m d ρ :=
  one_le_mul_of_one_le_of_one_le p.allowance_one (one_le_pow₀ p.one)

theorem sqrt_limit : Real.sqrt (limit m) = 1/m^22 := by
  have := p.pos
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity : 0 < 1/m^22)]
  unfold limit
  ring

theorem long : 1/Real.sqrt (limit m) ≤ N := by
  rw [p.sqrt_limit,one_div_one_div,p.size]
  exact pow_le_pow_right₀ p.one (by decide)

theorem small_coupling : 10*g*d ≤ 1 := by
  have h₁ : 10*d ≤ 256*d^2 := by nlinarith only [p.graph]
  have h₂ : ρ * (10*d) ≤ m^72 :=
    (mul_le_mul p.small (h₁.trans p.large) (by have := p.dpos; positivity)
      (by have := p.pos; positivity)).trans (by
        rw [←pow_succ]
        exact pow_le_pow_right₀ p.one (by decide))
  have := p.pos
  apply le_of_mul_le_mul_left _ (by positivity : 0 < m^72)
  linarith only [(mul_le_mul_of_nonneg_right p.bound
    (by have := p.dpos; positivity : 0 ≤ 10*d)).trans h₂]

theorem sqrt_bound : N*Real.sqrt (10*g*d) ≤ 4*d*m^2 := by
  have := p.pos
  have := p.dpos
  have := p.coupling
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),p.size]
  have hx := mul_le_mul_of_nonneg_right (p.bound.trans p.small)
    (show 0 ≤ 10*d by positivity)
  have hs : 10 ≤ 16*d*m := by
    linarith only [one_le_mul_of_one_le_of_one_le p.graph p.one]
  linarith only [hx,mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ d*m^3)]

theorem energy (hf : 1+F ≤ d) :
    6*g*(1+F+2*N*Real.sqrt (10*g*d)) + g*(16+F) ≤ coefficient d ρ/m^70 := by
  have hm := p.pos
  have hd := p.dpos
  have hg := p.coupling
  have hu : 6*(1+F+2*N*Real.sqrt (10*g*d)) + (16+F) ≤ 256*d^2*m^2 := by
    have h₁ : d ≤ d*m^2 := le_mul_of_one_le_right hd.le (one_le_pow₀ p.one)
    have h₂ : d*m^2 ≤ d^2*m^2 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ p.graph (by decide)) (sq_nonneg _)
    linarith only [p.sqrt_bound,hf,h₁,h₂,p.graph]
  rw [le_div_iff₀ (by positivity),coefficient]
  linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ g*m^70),
    mul_le_mul_of_nonneg_left p.bound (by positivity : 0 ≤ 256*d^2)]


theorem shell (hf : 1+F ≤ d) (hf₀ : 0 ≤ F) :
    1 ≤ 8*(N:ℝ)^2*d*limit m ∧
    6*g*(1+F+2*N*Real.sqrt (10*g*d)) + g*(16+F) ≤ limit m ∧
    g*(16+F)*N ≤ 8*(N:ℝ)^2*d*(limit m)^2 := by
  have hm := p.pos
  have hd := p.dpos
  have hg := p.coupling
  have he := (p.energy hf).trans
    (div_le_div_of_nonneg_right p.coefficient_small (by positivity))
  refine ⟨?_,he.trans ?_,?_⟩
  · rw [p.size,limit]
    field_simp
    linarith only [one_le_mul_of_one_le_of_one_le p.graph (one_le_pow₀ (n:=28) p.one)]
  · unfold limit
    field_simp
    exact one_le_pow₀ p.one
  have hd' := mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left (by positivity)).trans he) (Nat.cast_nonneg (α:=ℝ) N)
  refine hd'.trans ?_
  rw [p.size,limit]
  field_simp
  linarith only [one_le_mul_of_one_le_of_one_le p.graph (one_le_pow₀ (n:=14) p.one)]

theorem scaled_energy (hf : 1+F ≤ d) :
    8*(N:ℝ)^2*d*(6*g*(1+F+2*N*Real.sqrt (10*g*d))+g*(16+F)) ≤ allowance d ρ*m^2 := by
  have hm := p.pos
  have hd := p.dpos
  refine (mul_le_mul_of_nonneg_left (p.energy hf) (by positivity : 0 ≤ 8*(N:ℝ)^2*d)).trans_eq ?_
  rw [p.size,allowance]
  field_simp

theorem first_moment (hf : 1+F ≤ d) (hf₀ : 0 ≤ F) :
    1+8*(N:ℝ)^2*d*(6*g*(1+F+2*N*Real.sqrt (10*g*d))) ≤ 2*allowance d ρ*m^2 := by
  have := p.dpos
  have := p.coupling
  linarith only [p.scaled_energy hf,one_le_mul_of_one_le_of_one_le p.allowance_one
    (one_le_pow₀ (n:=2) p.one),show 0 ≤ 8*(N:ℝ)^2*d*(g*(16+F)) by positivity]

theorem energy_radius (hf : 1+F ≤ d) :
    8*(N:ℝ)^2*d*(6*g*(1+F+2*N*Real.sqrt (10*g*d))+g*(16+F)) ≤ radius m d ρ :=
  (p.scaled_energy hf).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ p.one (by decide : 2 ≤ 7)) (zero_le_one.trans p.allowance_one))

theorem width_radius : 8*(N:ℝ)^2*d*width m d ρ ≤ radius m d ρ := by
  have := p.pos
  rw [p.size,width,radius,allowance]
  apply le_of_eq
  field_simp

theorem width_pos : 0 < width m d ρ :=
  div_pos (zero_lt_one.trans_le p.coefficient_one) (pow_pos p.pos _)

theorem shell_width : 2*d*g^2*N*Real.sqrt (limit m) ≤ (width m d ρ)^2 := by
  have hm := p.pos
  have hd := p.dpos
  have hg := p.coupling
  have hd' : 2*d ≤ (256*d^2)^2 := by
    have hs := (show 2*d ≤ 256*d^2 by nlinarith only [p.graph])
    exact hs.trans (le_self_pow₀ (by linarith only [hs,p.graph]) (by decide))
  have hi := mul_le_mul hd' (pow_le_pow_left₀ (by positivity) p.bound 2)
    (by positivity) (by positivity)
  rw [p.sqrt_limit,p.size,width,coefficient]
  field_simp
  apply le_of_mul_le_mul_left _ hd
  linarith only [hi]

theorem tail {x : ℝ} (hx : (limit m)^2*x^2 ≤ (width m d ρ)^2) :
    N*x ≤ allowance d ρ*m^15 := by
  have hc := p.coefficient_one
  have hm := p.pos
  have ht := le_of_sq_le_sq (by rw [mul_pow]; exact hx : (limit m * x)^2 ≤ (width m d ρ)^2)
    p.width_pos.le
  have hb := (le_div_iff₀' p.hp).mpr ht
  refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) N)).trans ?_
  rw [p.size,width,limit,allowance]
  field_simp
  linarith only [p.graph]

end Scale

end Angular
end Squeezing.WeakAxis
