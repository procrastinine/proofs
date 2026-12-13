module

public import Squeezing.ChargeLimitUniversal

@[expose] public section

/-!
# A polarization bound before the logarithmic regime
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

open DiffuseSpin (product_density detector detector_sq detector_pos detector_plane)
variable {a c y r w : ℝ}

open CollectiveTraces

theorem trial_axis (h : Centered σ) (hm : 0 < magnetization σ) (hq : 0 ≤ q) (b : ℝ)
    (ht : detector σ 1 (-b) ^ 2 ≤ q * (b^2 * magnetization σ ^ 2)) :
    Witness σ q := by
  rw [detector_sq h.positive,transverse_normalized,secondZ_eq h.size h.axial] at ht
  rw [h.plane]
  refine ⟨hm.ne',unitScale b,-b*unitScale b,scale_unit b,?_⟩
  rw [unitScale,mul_pow,inv_pow,Real.sq_sqrt (by positivity)]
  have hh : secondY σ - 2*cross σ*b + b^2 ≤ (q*magnetization σ^2)*(1+b^2) := by
    linear_combination ht + mul_nonneg hq (sq_nonneg (magnetization σ))
  refine le_trans (b:=(secondY σ - 2*cross σ*b + b^2)/(1+b^2)) ?_
    ((div_le_iff₀ (by positivity)).mpr hh)
  apply le_of_eq
  ring_nf
  rw [inv_pow,Real.sq_sqrt (by positivity)]
  ring

theorem shot (hu : U ∈ unitary (Op N)) (hz : Commute U (jz N))
    (hp : 0 < p) (hb : p ≤ 1) (hn : 2 ≤ N)
    (h : Centered (evolve U (Mixed.state N p 0)))
    (hw : Witness (evolve U (Mixed.state N p 0)) q) :
    1 ≤ 2 * (N*p^2) * q := by
  let η := evolve U (Mixed.state N p 0)
  obtain ⟨hm,u,v,he,hr⟩ := h.plane.mp hw
  obtain ⟨hy,hb'⟩ := (density_bounds h.size h.positive h.trace).2.2.2
  have hq := h.witness_nonnegative hw
  have ha : magnetization η ^ 2 ≤ p^2 * (secondY η - cross η ^ 2) := by
    have ht := pow_le_pow_left₀ (by positivity) (detector_score hu hz hp hb hn 1 (-cross η)) 2
    rw [abs_one,one_mul,sq_abs,mul_pow,detector_sq h.positive,transverse_normalized,
      secondZ_eq h.size h.axial] at ht
    dsimp only [η] at *
    linear_combination ht
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hm)
  rw [one_mul]
  refine ha.trans (le_trans (mul_le_mul_of_nonneg_left
    ((determinant_inequality (B:=cross η) (V:=secondY η) he).trans
      (mul_le_mul_of_nonneg_left hr (by positivity))) (sq_nonneg p)) ?_)
  change p^2*((1+secondY η)*(q*magnetization η^2)) ≤ 2*(N*p^2)*q*magnetization η^2
  have hc : 1+secondY η ≤ 2*(N:ℝ) := by change secondY η ≤ _ at hb'; linarith
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc (show 0 ≤ q*magnetization η^2 by positivity))
    (sq_nonneg p)).trans_eq (by ring)

end Squeezing.ChargeLimit
