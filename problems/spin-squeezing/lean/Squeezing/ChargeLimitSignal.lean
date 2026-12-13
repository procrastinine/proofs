module

public import Squeezing.ChargeLimitMidpoint

@[expose] public section

/-!
# The contrast retained by the midpoint phase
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

open ChargeWave (phase norm_phase phase_add)
variable {f g : ℝ → ℝ} {a c y r w d m k : ℝ}

theorem phase_ratio (f : ℝ → ℝ) (x y : ℝ) :
    (phased f y * star (phased f x)).re = Real.cos (f x - f y) := by
  have hh : phased f y = ChargeWave.phase (f x - f y) * phased f x := by
    rw [phased,phased,←phase_add]
    congr 1
    ring
  rw [hh,mul_assoc,mul_comm (phased f x),show star (phased f x) =
      (starRingEnd ℂ) (phased f x) from rfl,←Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq,phased_unit,unit_phase]
  simp [-Complex.ofReal_cos,-Complex.ofReal_sin]

theorem ratio_bound (hr : 0 ≤ r) (hr' : r ≤ 1) (d m : ℝ) (t : Bool) :
    1 - d^2*(2*m^2+1/2) ≤
    (phased (shape r d) (m - if t then 1 else -1) * star (phased (shape r d) m)).re := by
  rw [phase_ratio]
  have hh : ∀ x : ℝ, x^2 ≤ 2*m^2+1/2 →
      1 - d^2*(2*m^2+1/2) ≤ Real.cos (bend r (d*x)) := by
    intro x hx
    apply le_trans _ (bend_signal hr hr' (d*x))
    rw [mul_pow]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hx (sq_nonneg _)) _
  cases t
  · change _ ≤ Real.cos (_ - shape r d (m - -1))
    rw [sub_neg_eq_add,←Real.cos_neg,neg_sub,shape_step hr]
    exact hh _ (by nlinarith [sq_nonneg (m-1/2)])
  change _ ≤ Real.cos (_ - shape r d (m-1))
  have ht := shape_step hr d (m-1)
  rw [sub_add_cancel,show m-1+1/2=m-1/2 by ring] at ht
  rw [ht]
  exact hh _ (by nlinarith [sq_nonneg (m+1/2)])

theorem component (f : ℝ → ℝ) (i : Fin N) :
    expval (sx i) (ChargeWave.state N (phased f)) =
      1/2 * ((∑ x : Config N, (phased f (SpinBath.bathCharge (ChainOperators.flip i x)/2) *
        star (phased f (SpinBath.bathCharge x/2))).re)/(2:ℝ)^N) := by
  have he (x : Config N) :
      plusX N (ChainOperators.flip i x) * star (plusX N x) = (1:ℂ)/2^N := by
    rw [←coherent_element,element_projector]
  rw [expval,PiLp.inner_apply,Complex.re_sum,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change ((1/2:ℂ) * (ChargeWave.state N (phased f)) (ChainOperators.flip i x) *
    star ((ChargeWave.state N (phased f)) x)).re = _
  rw [ChargeWave.apply_state,ChargeWave.apply_state,star_mul]
  set a := phased f _
  set b := phased f _
  rw [show 1/2*(a * plusX N (ChainOperators.flip i x)) * (star (plusX N x) * star b) =
      1/2*(a*star b) * (plusX N (ChainOperators.flip i x) * star (plusX N x)) by ring,he]
  rw [show (1:ℂ)/2^N = (((1:ℝ)/2^N:ℝ):ℂ) by push_cast; rfl,
    show (1:ℂ)/2 = (((1:ℝ)/2:ℝ):ℂ) by push_cast; rfl,Complex.mul_re,Complex.ofReal_im,
    mul_zero,sub_zero,Complex.ofReal_re,Complex.re_ofReal_mul]
  ring

theorem spin_lower (hr : 0 ≤ r) (hr' : r ≤ 1) (d : ℝ) (i : Fin N) :
    1/2*(1 - d^2*((N:ℝ)/2+1/2)) ≤
      expval (sx i) (ChargeWave.state N (phased (shape r d))) := by
  rw [component]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/2)
  have he : 1 - d^2*((N:ℝ)/2+1/2) =
      avg N (fun m => 1 - d^2*(2*m^2+1/2)) := by
    simp only [avg,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_add_distrib,
      sub_div,add_div,mul_div_assoc]
    rw [BinomialMoment.second]
    simp [Config]
    left
    ring
  rw [he,avg]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro x _
  rw [ChargeWave.spin_flip]
  exact ratio_bound hr hr' _ _ _

theorem retained (hn : 0 < (N:ℝ)) (hr : 0 ≤ r) (hr' : r ≤ 1) (hp : 0 ≤ p) (d : ℝ) :
    p*(1 - d^2*((N:ℝ)/2+1/2)) ≤ magnetization (shaped N (shape r d) p) := by
  rw [shaped_signal]
  apply mul_le_mul_of_nonneg_left _ hp
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
    spin_lower (N:=N) hr hr' d i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  simp only [expval,jx,sum_apply,inner_sum,Complex.re_sum] at hh ⊢
  exact le_trans (by field_simp; exact le_rfl) (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)/N))

end Squeezing.ChargeLimit
