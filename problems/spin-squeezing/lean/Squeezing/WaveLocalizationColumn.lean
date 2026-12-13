module

public import Squeezing.WaveLocalizationDuhamel

@[expose] public section

/-!
# Bounds on individual columns and their spatial tails
-/

noncomputable section
namespace Squeezing.WaveLocalization
open Finset

variable {ι : Type*} [Fintype ι] [PseudoMetricSpace ι]
variable {C d s R σ δ r K : ℝ}

variable {A : Operator ι} {G t L : ℝ}

def size (C d δ : ℝ) := Real.sqrt (volume C d (2*order d δ))

theorem size_nonneg (C d δ : ℝ) : 0 ≤ size C d δ := Real.sqrt_nonneg _

theorem order_excess (d : ℝ) (hδ : 0 < δ) : d < 2*order d δ := by
  unfold order
  linarith only [hδ]

theorem outside_sum (g : Growth ι C d) (x : ι) (hδ : 0 < δ) (hL : 1 ≤ L)
    (R : ℝ) (v : Vectors ι) (S : Finset ι)
    (he : ∀ i ∈ S, radius L x i = radius R x i) :
    ∑ i ∈ S, |v i| ≤ size C d δ * L^(-δ) * ‖scale x R (order d δ) v‖ := by
  let r := order d δ
  let w := scale x R r v
  have hp := one_pos.trans_le hL
  have hs : 0 ≤ size C d δ := size_nonneg _ _ _
  have hh (i) : 0 ≤ (radius L x i)^(-r) :=
    (Real.rpow_pos_of_pos (radius_pos hL _ _) _).le
  have hx (i) (hi : i ∈ S) : |v i| = (radius L x i)^(-r) * ‖w i‖ := by
    unfold w
    rw [scale_apply,←he i hi,Real.norm_eq_abs,abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (radius_pos hL _ _) _),←mul_assoc,
      ←Real.rpow_add (radius_pos hL _ _),neg_add_cancel,Real.rpow_zero,one_mul]
  rw [sum_congr rfl hx]
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun i _ _ => mul_nonneg (hh i) (norm_nonneg (w i))))
  rw [←sq_le_sq₀ (sum_nonneg fun i _ => mul_nonneg (hh i) (norm_nonneg (w i)))
    (by positivity),mul_pow,mul_pow,square_weight hp,size,
    Real.sq_sqrt (volume_nonneg g.constant (order_excess d hδ)),EuclideanSpace.norm_sq_eq]
  have hr := g.square_sum x hL (order_excess d hδ)
  rw [show d-2*order d δ = -(2*δ) by unfold order; ring] at hr
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul_of_nonneg_right hr (sum_nonneg fun i _ => sq_nonneg _))

theorem weighted_column (g : Growth ι C d) (h : Decay A K d σ)
    (hk : 0 ≤ K) (hδ : 0 < δ) (hu : δ ≤ 1) (hs : δ < σ)
    (ht : 0 ≤ t) (hG : 0 ≤ G) (hw : ∀ u ∈ Set.Icc 0 t, ‖wave A u‖ ≤ G)
    (hR : 1 ≤ R) (hb : t*G*(K*cost C d σ δ*R^(-δ)) ≤ 1/2) (x : ι) :
    ‖scale x R (order d δ) (wave A t (unit x))‖ ≤ 2*G*R^(order d δ) := by
  have hc := cost_nonneg (d:=d) g.constant hs
  have hR' := one_pos.trans_le hR
  have hv := transport ht hw hG (commutator g h hk hδ hu hs x hR) (by positivity) hb (unit x)
  rw [scale_unit _ hR,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hR' _),
    unit_norm,mul_one] at hv
  exact hv

theorem column (g : Growth ι C d) (h : Decay A K d σ)
    (hk : 0 ≤ K) (hδ : 0 < δ) (hu : δ ≤ 1) (hs : δ < σ)
    (ht : 0 ≤ t) (hG : 0 ≤ G) (hw : ∀ u ∈ Set.Icc 0 t, ‖wave A u‖ ≤ G)
    (hR : 1 ≤ R) (hb : t*G*(K*cost C d σ δ*R^(-δ)) ≤ 1/2) (x : ι) :
    ∑ i, |entry (wave A t) i x| ≤ 2*size C d δ * G * R^(d/2) := by
  have hR' := one_pos.trans_le hR
  apply (outside_sum g x hδ hR R (wave A t (unit x)) univ (fun _ _ => rfl)).trans
  have hc := weighted_column g h hk hδ hu hs ht hG hw hR hb x
  apply (mul_le_mul_of_nonneg_left hc (mul_nonneg (size_nonneg _ _ _) (by positivity))).trans_eq
  have he : R^(-δ)*R^(order d δ) = R^(d/2) := by
    rw [←Real.rpow_add hR',order,show -δ+(d/2+δ)=d/2 by ring]
  rw [←he]
  ring

theorem tail (g : Growth ι C d) (h : Decay A K d σ)
    (hk : 0 ≤ K) (hδ : 0 < δ) (hu : δ ≤ 1) (hs : δ < σ)
    (ht : 0 ≤ t) (hG : 0 ≤ G) (hw : ∀ u ∈ Set.Icc 0 t, ‖wave A u‖ ≤ G)
    (hR : 1 ≤ R) (hb : t*G*(K*cost C d σ δ*R^(-δ)) ≤ 1/2) (x : ι)
    (hL : R ≤ L) :
    ∑ i ∈ univ.filter (fun i => L ≤ dist i x), |entry (wave A t) i x| ≤
      2*size C d δ * G * R^(d/2)*(R/L)^δ := by
  have hR' := one_pos.trans_le hR
  have hL' := hR'.trans_le hL
  have he (i) (hi : i ∈ univ.filter (fun i => L ≤ dist i x)) :
      radius L x i = radius R x i := by
    have hj := (mem_filter.mp hi).2
    rw [radius,radius,max_eq_right hj,max_eq_right (hL.trans hj)]
  apply (outside_sum g x hδ (hR.trans hL) R (wave A t (unit x)) _ he).trans
  have hc := weighted_column g h hk hδ hu hs ht hG hw hR hb x
  apply (mul_le_mul_of_nonneg_left hc (mul_nonneg (size_nonneg _ _ _) (by positivity))).trans_eq
  rw [order,Real.rpow_add hR',Real.div_rpow hR'.le hL'.le,Real.rpow_neg hL'.le]
  ring

end Squeezing.WaveLocalization
