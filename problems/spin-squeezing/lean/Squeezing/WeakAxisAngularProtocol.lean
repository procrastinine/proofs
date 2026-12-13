module

public import Squeezing.WeakAxisAngularComparison
public import Squeezing.GraphCostSequence

@[expose] public section

/-!
# The first-minimum protocol for exchange graphs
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


open _root_.Filter
open scoped Topology
open CubicTime (scale size_pos)
open GraphCost (particles_top)
variable {n : ℕ → ℕ} {A : ∀ i, Op (n i+2)} {b γ : ℕ → ℝ} {d : ℝ}

def ratio (n : ℕ) (g : ℝ) :=
  (1 + (particles n)^2*g)/(particles n)^(1/12:ℝ)

def weak (n : ℕ → ℕ) (b : ℕ → ℝ) :=
  (∀ᶠ i in _root_.Filter.atTop, 0 < b i) ∧ Tendsto (fun i => ratio (n i) (b i)) _root_.Filter.atTop (𝓝 0)

def lengthScale (n : ℕ) := (particles n)^(1/36:ℝ)

theorem scale_conditions (hn : Tendsto n _root_.Filter.atTop _root_.Filter.atTop) (hb : weak n b) (d : ℝ) :
    ∀ᶠ i in _root_.Filter.atTop, 1 ≤ d → Scale (n i+2) (lengthScale (n i)) (b i) d
      (1+(particles (n i))^2*b i) := by
  have ht : Tendsto (fun i => lengthScale (n i)) _root_.Filter.atTop _root_.Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/36)).comp (particles_top hn)
  filter_upwards [hb.1,hb.2.eventually (gt_mem_nhds zero_lt_one),
    ht.eventually_ge_atTop 1,ht.eventually_ge_atTop (256*d^2)] with i hi hr hm hd
  intro h
  have he : lengthScale (n i)^36 = particles (n i) := by
    rw [lengthScale,←Real.rpow_mul_natCast (size_pos _).le]
    norm_num
  refine ⟨(size_real _).trans he.symm,hm,h,hd,hi,le_add_of_nonneg_right (by positivity),?_,?_⟩
  · rw [show (72:ℕ) = 36*2 by decide,pow_mul,he,mul_comm]
    exact le_add_of_nonneg_left zero_le_one
  rw [lengthScale,←Real.rpow_mul_natCast (size_pos _).le,
    show (1/36:ℝ)*↑(3:ℕ) = 1/12 by norm_num]
  exact (div_le_one (Real.rpow_pos_of_pos (size_pos _) _)).mp hr.le

theorem ratio_eq (n : ℕ) (g : ℝ) :
    ratio n g = (1+(particles n)^2*g)/(lengthScale n)^3 := by
  rw [ratio,lengthScale,←Real.rpow_mul_natCast (size_pos _).le]
  norm_num

/-- The graph conditions and the scaling of the couplings suffice.
The time-dependent comparison is a conclusion of this theorem. -/
theorem graph_protocol (hn : Tendsto n _root_.Filter.atTop _root_.Filter.atTop) (hb : weak n b)
    (hG : ∀ᶠ i in _root_.Filter.atTop, ∃ (K : Op (n i+2)) (W : Mat (n i+2)),
      Graph K W (γ i) d ∧ 1 ≤ d*γ i ∧ A i = K + (b i:ℂ) • component Z W) :
    Minimum.Protocol n A (fun i => 2*γ i*b i) (fun i => prefactor d*ratio (n i) (b i)) := by
  refine ⟨hn,?_,?_,?_,?_,?_,?_⟩
  · simpa only [mul_zero] using hb.2.const_mul (prefactor d)
  · filter_upwards [hG,hb.1] with i ⟨K,W,G,_,_⟩ hi
    exact mul_pos (mul_pos (by norm_num) G.row) hi
  · filter_upwards [hG] with i ⟨K,W,G,_,h⟩
    exact G.hermitian h
  · filter_upwards [hG] with i ⟨K,W,G,_,h⟩
    exact G.charge h
  · filter_upwards [hG] with i ⟨K,W,G,_,h⟩
    exact G.reflection h
  filter_upwards [hG,scale_conditions hn hb d] with i ⟨K,W,G,hc,h⟩ hs
  intro t ht T hT
  rw [ratio_eq]
  exact G.action (hs G.constant) h hc ht hT

theorem power_weak (hn : Tendsto n _root_.Filter.atTop _root_.Filter.atTop) (ha : 23/12 < a) :
    weak n (fun i => particles (n i)^(-a)) := by
  refine ⟨Eventually.of_forall (fun i => Real.rpow_pos_of_pos (size_pos _) _),?_⟩
  have ht := particles_top hn
  have h₁ := tendsto_const_nhds (x:=(1:ℝ)) |>.div_atTop
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/12)).comp ht)
  have h₂ := tendsto_const_nhds (x:=(1:ℝ)) |>.div_atTop
    ((tendsto_rpow_atTop (sub_pos.mpr ha)).comp ht)
  have hh := h₁.add h₂
  rw [zero_add] at hh
  apply hh.congr
  intro i
  have hp := size_pos (n i)
  simp only [ratio,Function.comp_apply,add_div]
  rw [Real.rpow_sub hp, Real.rpow_neg hp.le]
  congr 1
  rw [show (23/12:ℝ) = 2-1/12 by norm_num,Real.rpow_sub hp,
    Real.rpow_two]
  field_simp

end Angular
end Squeezing.WeakAxis
