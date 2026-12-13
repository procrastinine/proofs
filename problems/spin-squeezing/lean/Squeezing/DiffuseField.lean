module

public import Squeezing.DiffuseObservation

@[expose] public section

/-!
# Field fluctuations for any real vector of bond weights
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}
open MixedNoise GraphEnergy.Thermal
variable {B : Op N}

def shifted (D : Single) (c : ℝ) (i : Fin N) := site D i - (c:ℂ) • (1:Op N)

def field (D : Single) (c : ℝ) (w : Fin N → ℝ) := ∑ i, (w i:ℂ) • shifted D c i

theorem field_zero (D : Single) (w : Fin N → ℝ) : field D 0 w = row D w := by
  simp only [field,shifted,Complex.ofReal_zero,zero_smul ℂ (1:Op N),sub_zero,row]

theorem field_star {D : Single} (d : Axis D) (c : ℝ) (w : Fin N → ℝ) :
    star (field D c w) = field D c w := by
  simp only [field,shifted,star_sum_op,star_smul,star_sub (site D _) ((c:ℂ) • (1:Op N)),star_one,d.site_star,
    Complex.star_def,Complex.conj_ofReal]

theorem signal_field (h : H.toLinearMap.IsSymmetric) (hp : 0 ≤ p) (hu : p ≤ 1)
    (D : Single) (t c : ℝ) (w : Fin N → ℝ) :
    signal H p t (field D c w) = ∑ i, w i * (signal H p t (site D i) - c) := by
  simp only [field,shifted,signal_sum,signal_scale,signal_sub,signal_one h hp hu,mul_one]

theorem ad_shifted (A : Op N) (D : Single) (c : ℝ) (i : Fin N) :
    ad A (shifted D c i) = ad A (site D i) := by
  rw [shifted,map_sub,map_smul,show ad A 1 = 0 by rw [ad_eq,mul_one,one_mul,sub_self],
    show (c:ℂ) • (0:Op N) = 0 by ext v x; simp [smul_apply],sub_zero]

theorem ad_site (A : Op N) (D : Single) (i : Fin N) :
    ‖ad A (site D i)‖ ≤ ‖ad A (localOp D i)‖ := by
  rw [site,map_smul,norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)

theorem field_bound (h : H.toLinearMap.IsSymmetric) (b : Bool) (c t : ℝ)
    (w : Fin N → ℝ) (i : Index N) :
    ‖ad (probe i) (translate H (field (direction b) c w) t)‖ ≤
      ∑ j, response H t (key b j) i * |w j| := by
  rw [field,translate_sum,map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [translate_smul,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_comm,
    ←pull_norm h,pull,ad_shifted]
  refine mul_le_mul_of_nonneg_right ((ad_site _ _ _).trans ?_) (abs_nonneg _)
  rw [response,←pull_norm h]
  rfl

theorem noise (h : H.toLinearMap.IsSymmetric) (a : Expansion H k J R)
    (hp : 0 ≤ p) (hu : p ≤ 1) (b : Bool) (c t : ℝ) (w : Fin N → ℝ) :
    amplitude H p t (field (direction b) c w) ≤
      bound k J t * len w + |signal H p t (field (direction b) c w)| := by
  let A := field (direction b) c w
  have ha : A.toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (field_star (axis_direction b) _ _)
  let f (i : Index N) := ‖ad (probe i) (translate H A t)‖
  have hl : len f ≤ bound k J t * len w := by
    have hr := ((response_schur h a t).submatrix (key_inj N b) Function.injective_id).flip
    rw [←len_abs w]
    exact (len_upper (fun i => norm_nonneg _) (field_bound h b c t w)).trans
      (hr.estimate _)
  have hp' : amplitude H p t A ^2 - signal H p t A^2 ≤ len f^2 := by
    rw [len_sq,Fintype.sum_prod_type]
    simp only [f,Fintype.sum_bool,probe,direction,Bool.false_eq_true,ite_false,ite_true]
    exact poincare_norm hp hu (translate_symmetric ha)
  change amplitude H p t A ≤ _ + |signal H p t A|
  refine le_trans ?_ (add_le_add hl (le_refl _))
  have hf := len_pos f
  have hm := abs_nonneg (signal H p t A)
  nlinarith only [hp',hf,hm,sq_abs (signal H p t A),mul_nonneg hf hm]

end Squeezing.DiffuseSpin
