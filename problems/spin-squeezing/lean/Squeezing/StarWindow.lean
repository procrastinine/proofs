module

public import Squeezing.StarCost
public import Squeezing.ExchangeStarJump
public import Squeezing.ExchangeStarExpansion
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section

/-!
# A window of width √m around a return
-/

noncomputable section
namespace Squeezing.Star
open Filter
open scoped Topology

open ChainOperators Exchange SpinBath Mixed MixedNoise PairNoise
open scoped InnerProductSpace
open ExchangeStar
open Complex (I)

/-- We write w=√m and μ=lim w^5/N. The coefficients are those
of the two-sector approximation of the normalized spin action. -/
def scale (w : ℝ) (N : ℕ) := w^5/(N:ℝ)

def linear (a ρ g w u : ℝ) := (w^2 * c a ρ g u + ρ*g^2*B₁ u)/2

def third (a ρ g w u : ℝ) (N : ℕ) :=
  w*cubic a ρ g u * scale w N/8

def fifth (a ρ g w u : ℝ) (N : ℕ) :=
  quintic a ρ g u * (scale w N)^2 / 32

def leading (ρ g w u : ℝ) : ℂ := I * (g*Real.sqrt ρ:ℝ) * ((w:ℂ)*R₀ u)

def correction (a ρ g w u : ℝ) (N : ℕ) : ℂ :=
  I * (g*Real.sqrt ρ:ℝ) *
    ((g:ℂ)^2 * R₂ u - (c a ρ g u:ℂ)^2*R₀ u/2) * (scale w N:ℂ)/4

def Tune (a ρ g : ℝ) := cubic a ρ g 1 = 0

theorem tune_iff (a ρ g : ℝ) :
    Tune a ρ g ↔ (a-2*ρ*g^2/Ω)^3 = 72*ρ*g^4/Ω^3 := by
  rw [Tune,cubic,c_one,d_one]
  constructor
  · intro h; linear_combination -6*h
  intro h; linear_combination -h/6

structure Scale (w : ℕ → ℝ) (N : ℕ → ℕ) (μ : ℝ) : Prop where
  grows : Tendsto w atTop atTop
  ratio : Tendsto (fun k => scale (w k) (N k)) atTop (𝓝 μ)
  positive : 0 < μ

def Detector {N : ℕ → ℕ} (σ : ∀ k, Op (N k)) (a ρ g : ℝ) (w u ε : ℕ → ℝ) :=
  Path σ (fun k => linear a ρ g (w k) (u k))
    (fun k => third a ρ g (w k) (u k) (N k))
    (fun k => fifth a ρ g (w k) (u k) (N k))
    (fun k => leading ρ g (w k) (u k))
    (fun k => correction a ρ g (w k) (u k) (N k)) ε

variable {N : ℕ → ℕ} {σ : ∀ k, Op (N k)} {w u ε : ℕ → ℝ}
variable {a ρ g μ h U : ℝ}

theorem rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} (hf : HasDerivAt f f' U) (hz : f U = 0)
    (hu : Tendsto u atTop (𝓝 U))
    (hw : Tendsto (fun k => w k*(u k-U)) atTop (𝓝 h)) :
    Tendsto (fun k => w k • f (u k)) atTop (𝓝 (h • f')) := by
  have hh := (continuousAt_dslope_same.mpr hf.differentiableAt).tendsto.comp hu
  rw [dslope_same,hf.deriv] at hh
  apply (hw.smul hh).congr'
  filter_upwards with k
  rw [Function.comp_apply,mul_smul,sub_smul_dslope,hz,sub_zero]

theorem near_return (hw : Tendsto w atTop atTop)
    (ht : Tendsto (fun k => w k*(u k-U)) atTop (𝓝 h)) : Tendsto u atTop (𝓝 U) := by
  have hu := (ht.div_atTop hw).add_const U
  rw [zero_add] at hu
  apply hu.congr'
  filter_upwards [hw.eventually (eventually_gt_atTop 0)] with k hk
  rw [mul_div_cancel_left₀ _ hk.ne',sub_add_cancel]

theorem linear_limit (hw : Tendsto w atTop atTop)
    (hu : Tendsto u atTop (𝓝 U)) (a ρ g : ℝ) :
    Tendsto (fun k => linear a ρ g (w k) (u k) / (w k)^2) atTop (𝓝 (c a ρ g U/2)) := by
  have hh := ((c_continuous a ρ g).tendsto U).comp hu
  have hb := (((B₁_continuous.tendsto U).comp hu).const_mul (ρ*g^2)).div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hw)
  have ht := (hh.add hb).div_const 2
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [hw.eventually (eventually_gt_atTop 0)] with k hk
  simp only [Function.comp_apply,linear]
  field_simp

end Squeezing.Star
