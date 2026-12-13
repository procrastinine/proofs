module

public import Squeezing.GraphSpinAngleSize
public import Squeezing.GraphSpinSparseError

@[expose] public section

/-!
# The angular velocity between two adjacent charge records
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
variable {S q a b : ℝ} {d i j k l N : ℕ}

open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture
  GraphEnergy GraphEnergy.Sharp SpinTraces OAT Mixed
open Complex (I)
open scoped InnerProductSpace
variable {H T L R : Op N} {A B : Single} {W : Mat N}

open ProductEnergy (raising)
open GibbsSymmetry
open GraphEnergy.Gaussian.Balance (site_next site_injective)
open GraphEnergy.Gaussian.Balance.Packet (C C_star C_idem C_charge P_star P_C D edge Ladders)
local notation "chargeAt" => GraphEnergy.Gaussian.Balance.site
variable (s : Ladders N)

open GraphDynamics
open RotationSpectrum.Magnet (star_norm)
variable {p : Parameters} {K : Op N} {x z : Mat N} {r c : ℝ}

local notation "g" => generator K p.J x z
local notation "r₀" => GraphEnergy.cost x x z

def central (N j : ℕ) := 16*|chargeAt N j| ≤ (N:ℝ)

def localError (W : Mat N) (r : ℝ) (j : ℕ) :=
  Sparse.gamma W r + (1+|chargeAt N j|)*r/N

def blockScale (p : Parameters) := 30720*p.formScale + 16

theorem blockScale_pos (p : Parameters) : 0 < blockScale p := by
  unfold blockScale
  have := p.form_pos
  positivity

theorem localError_nonneg (W : Mat N) (hr : 0 ≤ r) (j : ℕ) : 0 ≤ localError W r j :=
  add_nonneg (Sparse.gamma_nonneg _ _) (by positivity)

theorem central_range (hn : 16 ≤ N) (hl : 4*l ≤ N) (hj : central N j) :
    4 ≤ spin N l ∧ (N:ℝ) ≤ 4*spin N l ∧ |chargeAt N j| ≤ spin N l/4 ∧
      l ≤ j ∧ j+1 ≤ N-l := by
  have hn' : (16:ℝ) ≤ N := by exact_mod_cast hn
  have hl' : 4*(l:ℝ) ≤ N := by exact_mod_cast hl
  unfold central at hj
  have hp : 4 ≤ spin N l := by unfold spin; linarith
  have hN : (N:ℝ) ≤ 4*spin N l := by unfold spin; linarith
  refine ⟨hp,hN,by linarith,?_,?_⟩
  · have h : (l:ℝ) ≤ j := by
      unfold GraphEnergy.Gaussian.Balance.site at hj
      linarith [neg_le_abs ((j:ℝ)-N/2)]
    exact_mod_cast h
  have h : (j:ℝ)+1+l ≤ N := by
    unfold GraphEnergy.Gaussian.Balance.site at hj
    linarith [le_abs_self ((j:ℝ)-N/2)]
  have : j+1+l ≤ N := by exact_mod_cast h
  omega

theorem even_step (h : Admissible p K x z) (hn : 16 ≤ N) (hl : 4*l ≤ N)
    (hk : k+d=l) (hd : d=0 ∨ d=2) (hj : central N j) :
    N * ‖record s g (j+1) k l - record s g j k l‖ ≤
      30720*p.formScale*((1+|chargeAt N j|)*r₀/N) * (1+(l:ℝ)/r₀)^2 := by
  obtain ⟨hs,hN,hq,h₀,h₁⟩ := central_range hn hl hj
  have he := even_diff s (quad_rank (z-x)) h.size hk hd hs h₀ h₁ hq
  rw [quad_step s h.exchange.rotation h.size (by omega) hs hq p.J] at he
  have hv := he.trans (mul_le_mul_of_nonneg_left (same_size s h _ _ _) (by positivity))
  have hn' : (0:ℝ) < N := Nat.cast_pos.mpr h.size
  have hr := cost_pos x x z
  have hu : (l:ℝ)+r₀ ≤ r₀*(1+(l:ℝ)/r₀)^2 := by
    field_simp
    nlinarith [Nat.cast_nonneg (α:=ℝ) l]
  have hb := mul_le_mul_of_nonneg_left hu
    (show 0 ≤ (1+|chargeAt N j|)*p.formScale by have := p.form_pos; positivity)
  have hsq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn'.le hN 2)
    (norm_nonneg (record s g (j+1) k l - record s g j k l))
  rw [←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hn']
  linarith only [hv,hb,hsq]

theorem odd_step (h : Admissible p K x z) (hn : 16 ≤ N) (hl : 4*l ≤ N)
    (hk : k+1=l) (hj : central N j) :
    N * ‖record s g (j+1) k l - record s g j k l‖ ≤
      16*Sparse.gamma (z-x) r₀ * (1+(l:ℝ)/r₀)^2 := by
  obtain ⟨hs,hN,hq,h₀,h₁⟩ := central_range hn hl hj
  have he := odd_diff s (quad_rank (z-x)) h.size hk hs h₀ h₁ hq
  rw [quad_step s h.exchange.rotation h.size (by omega) hs hq p.J] at he
  have hc (i : Fin N) : ∑ j, (z-x) i j = 0 := by
    simp only [Matrix.sub_apply,Finset.sum_sub_distrib,h.axial.center,h.xy.center,sub_zero]
  have ht := peak_current s h.size hk (by omega) (h.axial.symm.sub h.xy.symm) hc (cost_one x x z)
  linarith only [ht,he,mul_le_mul_of_nonneg_right hN
    (norm_nonneg (record s g (j+1) k l - record s g j k l))]

theorem increment_ordered (h : Admissible p K x z) (hn : 16 ≤ N) (hl : 4*l ≤ N)
    (hk : k ≤ l) (hd : l ≤ k+2) (hj : central N j) :
    N * ‖record s g (j+1) k l - record s g j k l‖ ≤
      blockScale p * localError (z-x) r₀ j * (1+(l:ℝ)/r₀)^2 := by
  have hr := cost_pos x x z
  have ha := Sparse.gamma_nonneg (z-x) r₀
  have hb : 0 ≤ (1+|chargeAt N j|)*r₀/N := by positivity
  have hc := p.form_pos
  rw [blockScale,localError]
  by_cases ht : k+1=l
  · exact (odd_step s h hn hl ht hj).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) (by linarith) ha (by positivity)) (sq_nonneg _))
  exact (even_step s h hn hl (show k+(l-k)=l by omega) (by omega) hj).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) (by linarith) hb (by positivity)) (sq_nonneg _))

end Squeezing.GraphSpin.Angle
