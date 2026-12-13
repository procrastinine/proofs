module

public import Squeezing.GraphCostPure
public import Squeezing.GraphCostWindow

@[expose] public section

/-!
# From Heisenberg spin actions to a squeezing protocol

Only two actions on the initial product have to be estimated, along
the initial polarization and perpendicular to it. Charge conservation
makes the comparison vector for the third spin exact.
-/

noncomputable section
namespace Squeezing.GraphCost

open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime PairNoise Velocity Parity
open Filter
open scoped Topology InnerProductSpace

variable {N n : ℕ} {H A B : Op N}

def normalized (A : Op N) : Space N :=
  ((2/Real.sqrt (N:ℝ):ℝ):ℂ) • A (plusX N)

theorem normalized_pair (hH : H.toLinearMap.IsSymmetric) (hA : A.toLinearMap.IsSymmetric)
    (B : Op N) (t : ℝ) :
    fit (normalized (translate H A t)) (normalized (translate H B t)) =
      4/(N:ℝ)*mean (quench H t) (A*B) := by
  rw [pair_translation hH hA,fit,normalized,normalized,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.re_ofReal_mul,←mul_assoc,←sq,div_pow,
    Real.sq_sqrt (by positivity)]
  norm_num

theorem normalized_square (hH : H.toLinearMap.IsSymmetric) (hA : A.toLinearMap.IsSymmetric)
    (t : ℝ) :
    ‖normalized (translate H A t)‖^2 = 4/(N:ℝ)*mean (quench H t) (A^2) := by
  rw [sq A,←normalized_pair hH hA,fit,Ward.norm_square]

theorem normalized_charge {H : Op (n+2)} (hH : H.toLinearMap.IsSymmetric)
    (hc : Commute H (jz (n+2))) (t : ℝ) :
    ‖normalized (jz (n+2))‖ = 1 := by
  have hh := normalized_square hH (axial_symmetric (n+2)) t
  rw [translate_unchanged hH hc,conserved_axial hH hc] at hh
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [hh]
  field_simp

theorem normalized_cross (hH : H.toLinearMap.IsSymmetric) (hc : Commute H (jz N)) (t : ℝ) :
    fit (normalized (jz N)) (normalized (translate H (jy N) t)) = cross (quench H t) := by
  have ha := normalized_pair hH (axial_symmetric N) (jy N) t
  have hb := normalized_pair hH (conjugate_symmetric N) (jz N) t
  have he (v w : Space N) : fit v w = fit w v := by
    rw [fit,fit,←inner_conj_symm w v,Complex.conj_re]
  rw [translate_unchanged hH hc] at ha hb
  rw [he] at hb
  rw [cross,mean_add]
  linear_combination ha/2 + hb/2

theorem normalized_distance (A B : Op N) :
    ‖normalized A - normalized B‖ = 2/Real.sqrt (N:ℝ)*‖(A-B) (plusX N)‖ := by
  rw [normalized,normalized,←smul_sub,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity),sub_apply]

theorem contrast_distance (H G : Op N) (t : ℝ) :
    |magnetization (quench H t) - magnetization (quench G t)| ≤
      2/(N:ℝ)*‖(translate H (jx N) t - translate G (jx N) t) (plusX N)‖ := by
  rw [magnetization,magnetization,←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)/N),
    mean_translation,mean_translation,←Complex.sub_re,←inner_sub_right,sub_apply]
  gcongr
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq
    (by rw [plusX_norm,one_mul]))

/-- An estimate on each unnormalized spin action. -/
def Action (H : Op N) (a E t : ℝ) (Z : Op N) :=
  ‖(translate H Z t - translate (ideal N a) Z t) (plusX N)‖ ≤ |t| * E

theorem rescale {a : ℝ} (ha : a ≠ 0) (E t : ℝ) :
    |a*t/2| * (4*E/|a|) = 2*(|t| * E) := by
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ))]
  field_simp
  ring

theorem transfer_contrast {κ : ℝ} {H : Op (n+2)} {a E t : ℝ} (hH : H.toLinearMap.IsSymmetric)
    (hc : Commute H (jz (n+2))) (hp : ∀ v, allX (n+2) (H v) = H (allX (n+2) v))
    (ha : a ≠ 0) (hy : Action H a E t (jy (n+2)))
    (hx : |magnetization (quench H t) - magnetization (quench (ideal (n+2) a) t)| ≤
      2*(|t| * E)/particles n + κ*((4*E/|a|)/Real.sqrt (particles n))) :
    Transfer (quench H t) (a*t/2) (4*E/|a|) κ := by
  have hi := ideal_symmetric (n+2) a
  have hm := state_moments n (a*t/2/particles n)
  rw [←ideal_quench] at hm
  refine Transfer.of_vectors_with (quench_centered hH hc hp t) (normalized (jz (n+2)))
    (normalized (translate H (jy (n+2)) t))
    (normalized (translate (ideal (n+2) a) (jy (n+2)) t)) (normalized_charge hH hc t)
    (normalized_square hH (conjugate_symmetric _) _) (normalized_cross hH hc t) ?_ ?_ ?_ ?_
  · exact (normalized_square hi (conjugate_symmetric _) _).trans hm.2.1
  · exact (normalized_cross hi (ideal_charge _ _) _).trans hm.2.2.1
  · rw [normalized_distance,rescale ha]
    refine (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 2/Real.sqrt ((n+2:ℕ):ℝ))).trans_eq ?_
    rw [particles]
    push_cast
    ring
  · rw [←hm.1,rescale ha]
    exact hx

theorem transfer {H : Op (n+2)} {a E t : ℝ} (hH : H.toLinearMap.IsSymmetric)
    (hc : Commute H (jz (n+2))) (hp : ∀ v, allX (n+2) (H v) = H (allX (n+2) v))
    (ha : a ≠ 0) (hx : Action H a E t (jx (n+2))) (hy : Action H a E t (jy (n+2))) :
    Transfer (quench H t) (a*t/2) (4*E/|a|) := by
  refine transfer_contrast hH hc hp ha hy ?_
  rw [zero_mul,add_zero]
  apply (contrast_distance H _ t).trans
  refine (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (2:ℝ)/((n+2:ℕ):ℝ))).trans_eq ?_
  rw [particles]
  push_cast
  ring

variable {m : ℕ → ℕ} {E : ℕ → ℝ}

theorem Small.rescale (h : Small m E) (a : ℝ) :
    Small m (fun k => 4*E k/|a|) := by
  have hh := ((show Tendsto _ _ _ from h).const_mul 4).div_const |a|
  rw [mul_zero,zero_div] at hh
  apply hh.congr'
  filter_upwards with k
  ring

theorem Sharp.rescale (h : Sharp m E) (a : ℝ) :
    Sharp m (fun k => 4*E k/|a|) := by
  have hh := ((show Tendsto _ _ _ from h).const_mul 4).div_const |a|
  rw [mul_zero,zero_div] at hh
  apply hh.congr'
  filter_upwards with k
  ring

theorem Critical.rescale (h : Critical m E) {a : ℝ} (ha : a ≠ 0) :
    Critical m (fun k => 4*E k/|a|) := by
  obtain ⟨C,hC,hb⟩ := h
  refine ⟨4*C/|a|,by positivity,?_⟩
  filter_upwards [hb] with k hk
  rw [abs_div,abs_abs,abs_mul,abs_of_pos (by norm_num : 0 < (4:ℝ))]
  exact le_trans (le_of_eq (by ring)) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hk (by norm_num : 0 ≤ (4:ℝ))) (abs_nonneg _))

theorem protocol {H : ∀ k, Op (m k+2)} {a : ℝ} (hn : Tendsto m atTop atTop)
    (ha : a ≠ 0) (hE : Small m E)
    (hH : ∀ᶠ k in atTop, (H k).toLinearMap.IsSymmetric)
    (hc : ∀ᶠ k in atTop, Commute (H k) (jz (m k+2)))
    (hp : ∀ᶠ k in atTop, ∀ v, allX (m k+2) (H k v) = H k (allX (m k+2) v))
    (hb : ∀ᶠ k in atTop, ∀ t : ℝ, 0 ≤ t → Action (H k) a (E k) t (jx (m k+2)) ∧
      Action (H k) a (E k) t (jy (m k+2))) :
    Family (n:=m) (fun k => quench (H k)) a (fun k => 4*E k/|a|) := by
  refine ⟨hn,ha,?_,hE.rescale a⟩
  filter_upwards [hH,hc,hp,hb] with k hk hq hu hv t ht
  exact transfer hk hq hu ha (hv t ht).1 (hv t ht).2

end Squeezing.GraphCost
