module

public import Squeezing.WaveLocalizationWeights
public import Squeezing.DiffuseSchur

@[expose] public section

/-!
# A Schur estimate and a square-summable correction
-/

noncomputable section
namespace Squeezing.WaveLocalization
open Finset

variable {ι : Type*} [Fintype ι] [PseudoMetricSpace ι]
variable {C d s R σ δ r K : ℝ}

open DiffuseSpin (len len_sq len_pos len_scale len_mono len_add len_abs Schur)

def spread (C d s r : ℝ) := Real.sqrt (volume C d (2*s)*volume C d (2*r))

def order (d δ : ℝ) := d/2 + δ

def cost (C d σ δ : ℝ) :=
  slope (order d δ) *
    (volume C d (d+σ-δ) + spread C d (d+σ-order d δ) (order d δ))

theorem cost_nonneg (hc : 0 ≤ C) (hs : δ < σ) : 0 ≤ cost C d σ δ :=
  mul_nonneg (slope_nonneg _) (add_nonneg (volume_nonneg hc (by linarith only [hs]))
    (Real.sqrt_nonneg _))

theorem square_weight {a : ℝ} (ha : 0 < a) (r : ℝ) :
    (a^(-r))^2 = a^(-(2*r)) := by
  rw [sq,←Real.rpow_add ha]
  ring_nf

namespace Growth
variable (g : Growth ι C d)
include g

theorem schur (hs : d < s) : Schur (kernel s : ι → ι → ℝ) (volume C d s) := by
  refine ⟨volume_nonneg g.constant hs,kernel_nonneg _,?_,fun j => g.unit_sum j hs⟩
  intro i
  exact le_trans (le_of_eq (sum_congr rfl fun j _ => kernel_symm s i j)) (g.unit_sum i hs)

theorem square_sum (x : ι) (hR : 1 ≤ R) (hr : d < 2*r) :
    ∑ i, ((radius R x i)^(-r))^2 ≤ volume C d (2*r)*R^(d-2*r) := by
  simp only [square_weight (radius_pos hR x _) r]
  exact g.sum x hr hR

theorem double_sum (x : ι) (hR : 1 ≤ R) (hr : d < 2*r) (hs : d < 2*s) :
    ∑ i, ∑ j, ((radius R x j)^(-r)*kernel s i j)^2 ≤
      spread C d s r ^ 2 * R^(d-2*r) := by
  have hx := volume_nonneg g.constant hs
  have hy := volume_nonneg g.constant hr
  rw [sum_comm,spread,Real.sq_sqrt (mul_nonneg hx hy),mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (g.square_sum x hR hr) hx)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  simp only [mul_pow,←mul_sum]
  rw [mul_comm (volume C d (2*s))]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [kernel,Real.one_rpow,mul_one] using g.square_sum j le_rfl hs

theorem tail (x : ι) (hR : 1 ≤ R) (hr : d < 2*r) (hs : d < 2*s) (v : ι → ℝ) :
    len (fun i => ∑ j, ((radius R x j)^(-r)*kernel s i j)*v j) ≤
      spread C d s r * R^(-(r-d/2)) * len v := by
  have hx : 0 ≤ spread C d s r := Real.sqrt_nonneg _
  have hR' := one_pos.trans_le hR
  have hv := len_pos v
  rw [←sq_le_sq₀ (len_pos _) (by positivity),len_sq,mul_pow,mul_pow,len_sq,
    square_weight hR',show -(2*(r-d/2)) = d-2*r by ring]
  apply le_trans _ (mul_le_mul_of_nonneg_right (g.double_sum x hR hr hs)
    (sum_nonneg fun _ _ => sq_nonneg _))
  rw [sum_mul]
  exact sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq _ _ _

theorem perturbation (x : ι) (hR : 1 ≤ R) (hk : 0 ≤ K) (hδ : 0 < δ)
    (hs : δ < σ) (u : ι → ℝ) {f : ι → ℝ}
    (hf : ∀ i, |f i| ≤ ∑ j, K*slope (order d δ) *
      (R^(-δ)*kernel (d+σ-δ) i j +
        (radius R x j)^(-order d δ)*kernel (d+σ-order d δ) i j) * |u j|) :
    len f ≤ K*cost C d σ δ * R^(-δ) * len u := by
  let v := fun j => |u j|
  let r := order d δ
  let b := d+σ-r
  let p := fun i => ∑ j, kernel (d+σ-δ) i j * v j
  let q := fun i => ∑ j, ((radius R x j)^(-r)*kernel b i j) * v j
  have hr : d < 2*r := by unfold r order; linarith only [hδ]
  have hb : d < 2*b := by unfold b r order; linarith only [hs]
  have hx : 0 ≤ K*slope r := mul_nonneg hk (slope_nonneg _)
  have hR' := one_pos.trans_le hR
  have hh (i) : |f i| ≤ K*slope r * (R^(-δ)*p i + q i) := by
    apply (hf i).trans_eq
    unfold p q b r v
    simp only [mul_assoc,add_mul,sum_add_distrib,mul_add,mul_sum]
  have hp := (g.schur (s:=d+σ-δ) (by linarith only [hs])).estimate v
  have hq := g.tail x hR hr hb v
  rw [show r-d/2 = δ by unfold r order; ring] at hq
  apply (len_mono hh).trans
  rw [len_scale,abs_of_nonneg hx]
  apply le_trans (b:=K*slope r *
    (R^(-δ)*(volume C d (d+σ-δ)*len v)+spread C d b r*R^(-δ)*len v))
  · apply mul_le_mul_of_nonneg_left _ hx
    apply (len_add (fun i => R^(-δ)*p i) q).trans
    rw [len_scale,abs_of_pos (Real.rpow_pos_of_pos hR' _)]
    exact add_le_add (mul_le_mul_of_nonneg_left hp (by positivity)) hq
  rw [show len v = len u from len_abs _]
  unfold cost b r
  exact le_of_eq (by ring)

end Growth

end Squeezing.WaveLocalization
