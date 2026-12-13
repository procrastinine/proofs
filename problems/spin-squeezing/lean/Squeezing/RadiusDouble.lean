module

public import Squeezing.RadiusRotate

@[expose] public section

/-!
# Double commutator estimates for the energy and number torque
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

variable {J : Mat N} {c : ℝ} {R S' R' : Single} {z w : ℂ}

theorem Mixer.pair_half (hb : Mixer B Δ K) {U : Fin N → Op N}
    (hu : ∀ i, star (U i) = U i) (V : Fin N → Op N) (v : Space N) :
    |expval (pair B U V) v| ≤ (mass U v + mass V v)/2 := by
  have hn := add_nonneg (mass_nn U v) (mass_nn V v)
  refine (sq_le_sq.mp ((hb.pair_sq hu V v).trans ?_)).trans_eq
    (abs_of_nonneg (div_nonneg hn (by norm_num)))
  nlinarith only [sq_nonneg (mass U v - mass V v),hn]

theorem cuts_pair_left (ha : Averages A d) (hb : Mixer B Δ K) (hj : Averages J c)
    (h : Turn S R z) (g : Turn S' R' w) (v : Space N) :
    |expval (pair B (field (cuts A J) S) (field A S')) v| ≤
      c * expval (M N (N*d)) v := by
  have hm := M_nn (zero_le_one.trans ha.scale) v
  have he := mul_le_mul (cuts_total ha hj h.input v) (ha.cap_field g.input v)
    (mass_nn _ _) (mul_nonneg (sq_nonneg c) hm)
  refine (sq_le_sq.mp ((hb.pair_sq (field_star h.axis _) _ v).trans
    (he.trans_eq ?_))).trans_eq (abs_of_nonneg (mul_nonneg hj.positive hm))
  ring

theorem cuts_pair_right (ha : Averages A d) (hb : Mixer B Δ K) (hj : Averages J c)
    (h : Turn S R z) (g : Turn S' R' w) (v : Space N) :
    |expval (pair B (field A S) (field (cuts A J) S')) v| ≤
      c * expval (M N (N*d)) v := by
  have hm := M_nn (zero_le_one.trans ha.scale) v
  have he := mul_le_mul (ha.cap_field h.input v) (cuts_total ha hj g.input v)
    (mass_nn _ _) hm
  refine (sq_le_sq.mp ((hb.pair_sq (field_star h.axis _) _ v).trans
    (he.trans_eq ?_))).trans_eq (abs_of_nonneg (mul_nonneg hj.positive hm))
  ring

theorem cut_pair_sum (ha : Averages A d) (hb : Mixer B Δ K) (hj : Averages J c)
    (h : Turn S R z) (g : Turn S' R' w) (v : Space N) :
    |expval (∑ k, pair B (field (cut A J k) R) (field (cut A J k) R')) v| ≤
      c * expval (M N (N*d)) v := by
  rw [eval_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun k _ =>
      hb.pair_half (field_star h.flip.axis (cut A J k)) (field (cut A J k) R') v).trans ?_)
  rw [←Finset.sum_div,Finset.sum_add_distrib]
  linarith only [cut_total ha hj h.output v,cut_total ha hj g.output v]

theorem double_pair (ha : Averages A d) (hb : Mixer B Δ K) (hj : Averages J c)
    (h : Turn S R z) (g : Turn S' R' w) (v : Space N) :
    |expval (doubleAd J (pair B (field A S) (field A S'))) v| ≤
      4 * c * expval (M N (N*d)) v := by
  obtain ⟨a,ha',hprod⟩ := h.sign g
  rw [doubleAd_pair h g hprod,form_add,form_add,expval_rsmul]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,ha',abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [cuts_pair_left ha hb hj h g v,cuts_pair_right ha hb hj h g v,
    cut_pair_sum ha hb hj h g v]

theorem double_G (ha : Averages A d) (hb : Mixer B Δ K) (hj : Averages J c)
    (F : ℝ) (v : Space N) :
    |expval (doubleAd J (G (profile A B) Δ F)) v| ≤
      4*K*c * expval (M N (N*d)) v := by
  have hm := M_nn (zero_le_one.trans ha.scale) v
  have h1 := mul_le_mul hb.anisotropy (double_pair ha hb hj turn_z turn_z v)
    (abs_nonneg _) hb.positive.le
  have h2 := mul_le_mul_of_nonneg_right hb.one (mul_nonneg hj.positive hm)
  rw [G,H_eq,map_add,map_neg,map_smul,map_smul,doubleAd_one,Sharp.op_scale_zero,
    add_zero,map_add,map_add,doubleAd_x,zero_add,map_smul,eval_neg,expval_rsmul,
    form_add,expval_rsmul,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  rw [abs_mul]
  linarith only [h1,h2,double_pair ha hb hj turn_y turn_y v]

theorem double_T (ha : Averages A d) (hb : Mixer B Δ K) (hj : Averages J c)
    (v : Space N) :
    |expval (doubleAd J (T (profile A B) Δ)) v| ≤
      8*K*c * expval (M N (N*d)) v := by
  have hc : 0 ≤ (1-Δ)/2 := by linarith only [hb.easy]
  have hc' : (1-Δ)/2 ≤ K := by linarith only [hb.one,(neg_le_abs _).trans hb.anisotropy]
  rw [T_eq,map_smul,map_add,expval_rsmul,form_add,abs_mul,abs_of_nonneg hc]
  refine (mul_le_mul hc' ((abs_add_le _ _).trans
    (add_le_add (double_pair ha hb hj turn_y turn_z v) (double_pair ha hb hj turn_z turn_y v)))
    (abs_nonneg _) hb.positive.le).trans_eq ?_
  ring

end Squeezing.Radius
