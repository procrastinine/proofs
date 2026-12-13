module

public import Squeezing.RadiusDouble

@[expose] public section

/-!
# Quadratic forms tested on the local excitation projections
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

variable {J : Mat N} {L : Op N}

def squares (J : Mat N) : Op N := ∑ i, count J i * count J i

def average (J : Mat N) (L : Op N) (v : Space N) :=
  ∑ i, expval L (count J i v)

def weighted (F : ℝ) (L : Op N) (v : Space N) :=
  F * expval L v + average 1 L v

theorem move {P : Op N} (h : star P = P) (v w : Space N) :
    ⟪v,P w⟫_ℂ = ⟪P v,w⟫_ℂ :=
  ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h) v w).symm

theorem average_identity (J : Mat N) (L : Op N) (v : Space N) :
    expval (squares J * L + L * squares J) v =
      2 * average J L v + expval (doubleAd J L) v := by
  simp only [squares,Finset.sum_mul,Finset.mul_sum,doubleAd_eval,average,
    ←Finset.sum_add_distrib,eval_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : expval (count J i * L * count J i) v = expval L (count J i v) := by
    rw [expval,mul_apply_eq_comp,mul_apply_eq_comp,move (count_star _ _)]
    rfl
  rw [ad_eq,ad_eq,mul_sub,sub_mul,←mul_assoc,←mul_assoc,mul_assoc L,
    form_add,eval_sub,eval_sub,eval_sub,h,←mul_assoc (count J i) L (count J i),h]
  ring

theorem squares_id (N : ℕ) : squares (1:Mat N) = number N := by
  simp only [squares,count_id,occ_sq,number]

theorem weighted_identity (F : ℝ) (L : Op N) (v : Space N) :
    expval (M N F * L + L * M N F) v =
      2 * weighted F L v + expval (doubleAd 1 L) v := by
  have h := average_identity (1:Mat N) L v
  rw [squares_id,form_add] at h
  rw [M,add_mul,mul_add,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,
    one_mul,mul_one,form_add,form_add,form_add,expval_rsmul,weighted]
  linarith only [h]

theorem occ_commute (i j : Fin N) : Commute (occ i) (occ j) := by
  unfold occ
  exact (commute_scale (Commute.one_right _) _).symm.sub_left
    ((commute_scale (Commute.one_right _) _).sub_right (parallel X _ _))

theorem occ_positive (i j : Fin N) (v : Space N) : 0 ≤ expval (occ i * occ j) v := by
  have he : star (occ i * occ j) = occ i * occ j := by
    rw [star_mul (occ i) (occ j),occ_star,occ_star,(occ_commute i j).eq]
  have hid : (occ i * occ j) * (occ i * occ j) = occ i * occ j := by
    rw [←mul_assoc,mul_assoc (occ i) (occ j) (occ i),(occ_commute j i).eq,←mul_assoc,
      occ_sq,mul_assoc,occ_sq]
  rw [← hid,square_form he]
  exact sq_nonneg _

theorem occ_commute_M (F : ℝ) (i : Fin N) : Commute (occ i) (M N F) :=
  (commute_scale (Commute.one_right _) _).add_right
    (Commute.sum_right _ _ _ fun j _ => occ_commute i j)

theorem weighted_M (F : ℝ) (v : Space N) : weighted F (M N F) v = ‖M N F v‖^2 := by
  have hz : doubleAd 1 (M N F) = 0 := by
    rw [doubleAd_eval]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [count_id,ad_eq (occ i) (M N F),(occ_commute_M _ _).eq,sub_self,map_zero]
  have h := weighted_identity F (M N F) v
  rw [form_add,hz,square_form (M_star _ _),show expval (0:Op N) v = 0 by
    simp [expval]] at h
  linarith only [h]

theorem number_norm (hf : 0 ≤ F) (v : Space N) : ‖number N v‖ ≤ ‖M N F v‖ := by
  have hm := square_form (M_star N F) v
  rw [M,add_mul,mul_add,mul_add] at hm
  simp only [GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,one_mul,mul_one,
    form_add,expval_rsmul,eval_one,square_form (number_star _)] at hm
  rw [M]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [hm,mul_nonneg hf (number_nn v),
    mul_nonneg hf (mul_nonneg hf (sq_nonneg ‖v‖))]

theorem squares_estimate (ha : Averages A d) (v : Space N) :
    mass (count A) v ≤ d * ‖number N v‖^2 := by
  have he (i : Fin N) : ‖count A i v‖^2 = ∑ j, ∑ k,
      A i j * A i k * expval (occ j * occ k) v := by
    rw [← square_form (count_star _ _)]
    simp only [count,nrow,Finset.sum_mul,Finset.mul_sum,GibbsSymmetry.scalar_mul,
      GibbsSymmetry.mul_scalar,smul_smul,←Complex.ofReal_mul,eval_sum,expval_rsmul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [mass,←square_form (number_star _),number]
  simp only [he,Finset.sum_mul,Finset.mul_sum,eval_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_mul]
  have hh : ∑ k, A k i * A k j ≤ d := by
    refine (Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (ha.cap k i) (ha.nn k j)).trans_eq ?_
    rw [← Finset.mul_sum,ha.cols,mul_one]
  rw [(occ_commute j i).eq]
  exact mul_le_mul_of_nonneg_right hh (occ_positive _ _ _)


theorem anticommutator {U L : Op N} (hu : star U = U) (hl : L.toLinearMap.IsSymmetric)
    (v : Space N) : expval (U * L + L * U) v = 2 * (⟪U v,L v⟫_ℂ).re := by
  have hh : ⟪v, L (U v)⟫_ℂ = ⟪L v, U v⟫_ℂ := (hl _ _).symm
  rw [form_add,expval,expval,mul_apply_eq_comp,mul_apply_eq_comp,move hu,hh,
    ← inner_conj_symm (U v) (L v),Complex.conj_re]
  ring

theorem square_anti (A : Mat N) (hl : L.toLinearMap.IsSymmetric) (v : Space N) :
    expval (squares A * L + L * squares A) v =
      2 * ∑ i, (⟪count A i v,count A i (L v)⟫_ℂ).re := by
  have hs : star (squares A) = squares A := by
    rw [squares,star_sum_op]
    apply Finset.sum_congr rfl
    intro i _
    rw [star_mul (count A i) (count A i),count_star]
  rw [anticommutator hs hl,squares,sum_apply,sum_inner,Complex.re_sum]
  refine congrArg (2*·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [mul_apply_eq_comp,move (count_star _ _)]

theorem square_anti_bound (ha : Averages A d) (hl : L.toLinearMap.IsSymmetric)
    (hf : 0 ≤ F) (v : Space N) :
    expval (squares A * L + L * squares A) v ≤ 2*d*‖M N F v‖*‖M N F (L v)‖ := by
  rw [square_anti A hl]
  have hh (u : Space N) : mass (count A) u ≤ d*‖M N F u‖^2 :=
    (squares_estimate ha u).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (number_norm hf u) 2) ha.positive)
  have hp := ha.positive
  have hb := (array_cs (fun i => count A i v) (fun i => count A i (L v))).trans
    (mul_le_mul (hh v) (hh (L v)) (mass_nn _ _) (by positivity))
  rw [show d*‖M N F v‖^2*(d*‖M N F (L v)‖^2) =
     (d*‖M N F v‖*‖M N F (L v)‖)^2 by ring] at hb
  have he := (le_abs_self _).trans ((sq_le_sq.mp hb).trans_eq (abs_of_nonneg (by positivity)))
  linarith only [he]

theorem average_G (ha : Averages A d) (hb : Mixer B Δ K) (v : Space N) :
    average A (G (profile A B) Δ (N*d)) v ≤
      d * (‖M N (N*d) v‖ * ‖M N (N*d) (G (profile A B) Δ (N*d) v)‖ +
        2*K * expval (M N (N*d)) v) := by
  have h := square_anti_bound ha (G_symm (profile A B) Δ (N*d)) (zero_le_one.trans ha.scale) v
  rw [average_identity] at h
  linarith only [h,(neg_le_abs _).trans (double_G ha hb ha (N*d) v)]

theorem weighted_G (ha : Averages A d) (hb : Mixer B Δ K) (v : Space N) :
    weighted (N*d) (G (profile A B) Δ (N*d)) v ≤
      ‖M N (N*d) v‖ * (‖G (profile A B) Δ (N*d) v‖ + 2*K*‖v‖) := by
  have h := weighted_identity (N*d) (G (profile A B) Δ (N*d)) v
  rw [anticommutator (M_star _ _) (G_symm _ _ _)] at h
  have hr := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜:=ℂ)
    (M N (N*d) v) (G (profile A B) Δ (N*d) v))
  linarith only [h,hr,(neg_le_abs _).trans (double_G ha hb ha.id (N*d) v),
    mul_le_mul_of_nonneg_left (eval_le_norm (M N (N*d)) v) hb.positive.le]

end Squeezing.Radius
