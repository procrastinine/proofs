module

public import Squeezing.ChargeLimitAchieve

@[expose] public section

/-!
# The fourth-root threshold is necessary for any charge-preserving dynamics
-/

noncomputable section
namespace Squeezing.ChargeLimit
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity hiding prepared
open Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
open GibbsSymmetry Exchange FieldRotation HybridProduct SignedReadout ThermalTail SpinBath OAT
open Filter
open scoped Topology
variable {N : ℕ} {σ L R A B G T U F H : Op N} {p x h s t b z C u v q : ℝ}

variable {a c r l ε : ℝ}
open Axial (profile profile_apply profile_symmetric)
open DiffuseSpin (detector)

theorem necessary_finite (hn : 2 ≤ N) (hp : 0 < p) (h₁ : 1 ≤ Real.log (N*p^2))
    (hq : q ≤ 1) (h : Real.log (N*p^2) ≤ q*(N*p^4)) :
    Real.log N / (N*p^4) ≤ 2*q := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hw : 1 ≤ N*p^4 := h₁.trans (h.trans (mul_le_of_le_one_left (by positivity) hq))
  have hh : Real.log N ≤ Real.log ((N*p^2)^2) :=
    Real.log_le_log hN (by linear_combination (N:ℝ) * hw)
  rw [Real.log_pow,Nat.cast_ofNat] at hh
  rw [div_le_iff₀ (by positivity)]
  linear_combination hh + 2*h

theorem must_grow {v u : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 0))
    (hu : ∀ᶠ i in atTop, 0 < u i)
    (hw : ∀ᶠ i in atTop, 1 ≤ u i * v i) :
    Tendsto u atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [hu,hw,hv.eventually_lt_const (one_div_pos.mpr (by
    positivity : 0 < |b|+1))] with i hi he hh
  have hv' : 0 < v i := pos_of_mul_pos_right (zero_lt_one.trans_le he) hi.le
  apply (le_abs_self b).trans
  apply le_of_mul_le_mul_right _ hv'
  rw [lt_div_iff₀ (by positivity)] at hh
  linarith only [hv',hh,he]

variable {n : ℕ → ℕ} {w q' : ℕ → ℝ} {V : ∀ i, Op (n i)} {f : ℕ → ℝ → ℝ}

def Above (n : ℕ → ℕ) (w : ℕ → ℝ) :=
  Tendsto (fun i => n i * (w i)^4 / Real.log (n i)) atTop atTop

theorem necessity (hn : Tendsto n atTop atTop)
    (hp : ∀ᶠ i in atTop, 0 < w i ∧ w i ≤ 1)
    (hu : ∀ᶠ i in atTop, V i ∈ unitary (Op (n i)) ∧ Commute (V i) (jz (n i)))
    (hw : Vanishing (fun i => evolve (V i) (Mixed.state (n i) (w i) 0))) :
    Above n w := by
  obtain ⟨q,hq,hv⟩ := hw
  have hs := hn.eventually (eventually_ge_atTop 2)
  have hpositive : ∀ᶠ i in atTop, 0 < (n i:ℝ) ∧ 0 < Real.log (n i) := by
    filter_upwards [hs] with i hi
    have h : 1 < (n i:ℝ) := by exact_mod_cast (show 1 < n i by omega)
    exact ⟨zero_lt_one.trans h,Real.log_pos h⟩
  have hx := hq.const_mul 2
  rw [mul_zero] at hx
  have hL : Tendsto (fun i => (n i:ℝ)*w i^2) atTop atTop := by
    apply must_grow hx
    · filter_upwards [hp,hpositive] with i hi he
      exact mul_pos he.1 (sq_pos_of_pos hi.1)
    filter_upwards [hs,hp,hu,hv] with i hi hw' hu' hv'
    obtain ⟨U,ha,hb,hd,hf⟩ := align hu'.1 hu'.2 hw'.1.le hw'.2 hi
    exact (shot ha hb hw'.1 hw'.2 hi hd (hf _ hv')).trans_eq (by ring)
  obtain ⟨L₀,hc⟩ := universal zero_lt_one (by norm_num)
  apply must_grow hx
  · filter_upwards [hp,hpositive] with i hi he
    exact div_pos (mul_pos he.1 (pow_pos hi.1 _)) he.2
  filter_upwards [hs,hp,hu,hv,hL.eventually (eventually_ge_atTop L₀),
    (Real.tendsto_log_atTop.comp hL).eventually (eventually_ge_atTop 1),
    hq.eventually_le_const zero_lt_one,hpositive] with i hi hi' hu' hv' h₁ h₂ h₃ hpos
  have hy := hc hu'.1 hu'.2 hi'.1 hi'.2 hi h₁ hv'
  rw [one_mul] at hy
  have he := necessary_finite hi hi'.1 h₂ h₃ hy
  rw [div_le_iff₀ (mul_pos hpos.1 (pow_pos hi'.1 _))] at he
  rw [div_mul_eq_mul_div,le_div_iff₀ hpos.2,one_mul,mul_comm]
  exact he

end Squeezing.ChargeLimit
