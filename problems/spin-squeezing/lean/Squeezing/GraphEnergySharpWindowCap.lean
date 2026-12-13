module

public import Squeezing.GraphEnergySharpAxialCap
public import Squeezing.GraphEnergyGaussianRadial
public import Squeezing.DiffuseFlatness

@[expose] public section

/-!
# The finite-volume critical pressure bound

A scalar support line a distance of order inverse square root of
volume above the transition costs only a bounded amount in log
partition function. It leaves enough margin to measure both soft
directions at their physical precision.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open Gaussian (step step_le step_normal step_pos step_sq)
open GraphDynamics
variable {N : ℕ} {P : Mat N} {A : Single}
  {J Jz β m c u v r a b t w q z δ η D κ τ s e C K : ℝ}

theorem critical_width (hc : 0 < c) (hu : 2 ≤ u) : width 2 c ≤ width u c := by
  unfold width
  gcongr

theorem critical_multiplier (hc : 0 < c) (hu : 2 ≤ u) (hu' : u ≤ 3) :
    multiplier u (width u c) ≤ multiplier 3 (width 2 c) := by
  have hp : 0 < u := by linarith only [hu]
  have h₁ := width_pos hp hc
  have h₂ := width_pos (by norm_num : (0:ℝ) < 2) hc
  have hl : |Real.log (width u c)| ≤ |Real.log (width 2 c)| := by
    rw [abs_of_nonpos (Real.log_nonpos h₁.le (width_le _ _)),
      abs_of_nonpos (Real.log_nonpos h₂.le (width_le _ _))]
    exact neg_le_neg (Real.log_le_log h₂ (critical_width hc hu))
  unfold multiplier modeCost rowBound sizeFactor
  gcongr

def windowPrice (C K c τ : ℝ) :=
  (C+2)^2/2 + multiplier 3 (width 2 c)*(1+K) + Real.log 4 - Real.log τ/2

theorem critical_cap (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hK : frob P ≤ K) (hC : 0 ≤ C) (hN : (C+2)*step N ≤ 1)
    (ha : 0 ≤ a) (hv : 0 ≤ v) (hx : a ≤ 2 + C*step N) (hy : v+2*τ ≤ 2)
    (ht : 0 < τ) (ht' : τ ≤ 1) (hA : A = X ∨ A = Y)
    (hb : |b| ≤ width 2 c) (hz : |z| ≤ width 2 c) :
    Capped (MeanField.coupling P a v + (step N : ℂ) • ((((N:ℝ)⁻¹:ℝ):ℂ) • casimir N) +
        (τ:ℂ) • ((((N:ℝ)⁻¹:ℝ):ℂ) • (jz N)^2) + (b:ℂ) • fields P +
        (z:ℂ) • cross A Z (P-uniform N))
      (N*Real.log 2 + Real.log (step N + max (2-a) 0)⁻¹ + windowPrice C K c τ) := by
  let u := 2 + (C+2)*step N
  let κ := (step N + max (2-a) 0)/4
  have hs := step_pos hn
  have hu : 2 ≤ u := le_add_of_nonneg_right (by positivity)
  have hu' : u ≤ 3 := by unfold u; linarith only [hN]
  have hk : 0 < κ := by unfold κ; positivity
  have hk' : κ ≤ 1 := by
    have h₁ : max (2-a) 0 ≤ 2 := max_le (by linarith only [ha]) (by norm_num)
    unfold κ
    linarith only [h₁,step_le hn]
  have ht₁ : a+step N+κ ≤ u := by
    unfold κ u
    rcases le_total 2 a with ha'|ha'
    · rw [max_eq_right (sub_nonpos.mpr ha')]
      linarith only [hx,hs]
    rw [max_eq_left (sub_nonneg.mpr ha')]
    linarith only [ha',hs,mul_nonneg hC hs.le]
  have ht₂ : v+step N+τ+τ ≤ u := by
    unfold u
    linarith only [hy,hs,mul_nonneg hC hs.le]
  have hw := critical_width hc hu
  have hq := DiffuseSpin.near_critical (u:=u) (x:=(C+2)*step N) le_rfl
  have hh := axial_cap h hg hn hc (by linarith only [hu]) ha hv ht₁ ht₂ hs.le ht.le
    hk hk' ht ht' hq hA (hb.trans hw) (hz.trans hw)
  have hm := mul_le_mul (critical_multiplier hc hu hu') (add_le_add_right hK 1)
    (by have := frob_nonneg P; positivity)
    (by unfold multiplier modeCost rowBound sizeFactor; positivity)
  have hw' : N * ((C+2)*step N)^2 = (C+2)^2 := by
    rw [mul_pow,←mul_assoc,mul_comm (N:ℝ),mul_assoc,step_normal hn,mul_one]
  have hlog : Real.log κ = Real.log (step N + max (2-a) 0) - Real.log 4 :=
    Real.log_div (by positivity) (by norm_num)
  intro σ d
  rw [Real.log_inv,windowPrice]
  linarith only [hh σ d,hm,hw',hlog]

end Squeezing.GraphEnergy.Sharp
