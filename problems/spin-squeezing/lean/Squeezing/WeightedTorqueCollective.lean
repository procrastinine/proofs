module

public import Squeezing.WeightedTorqueAverage

@[expose] public section

/-!
# Commutators with a collective spin

The first derivative of a collective spin has size at most a constant
times the square root of the number of sites in the field norm.
The second derivative has a bound on matrix elements independent of
system size because rotation preserves the spatial matrix.
-/

noncomputable section
namespace Squeezing.WeightedTorque

open ChainOperators GuardHilbert GraphEnergy HybridCasimir SpinTraces OAT
open GraphDynamics TowerIdentity
open Finset
open scoped InnerProductSpace

variable {N : ℕ} {W P : Mat N} {A B C : Single} {T : Op N} {a b : ℝ}

open Sharp (bilinear)

theorem Derivative.collective (h : Derivative W T a) (ha : Axis A) (v : Space N) :
    ‖ad T (halfSpin N A) v‖^2 ≤ N*(a^2*fieldForm W v) := by
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin N => (1:ℝ))
    (fun i => ‖ad T (site A i) v‖)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  rw [spin_total,map_sum,sum_apply]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans
    (hh.trans (mul_le_mul_of_nonneg_left ((h.site_bound ha).estimate v) (Nat.cast_nonneg _)))

theorem LocalTorque.squared (h : LocalTorque W T a) (hn : 0 < N) (ha : Axis A) :
    FormBound W ((((N:ℝ)⁻¹:ℝ):ℂ) • ((ad T (halfSpin N A)) * ad T (halfSpin N A))) (a^2) := by
  refine ⟨sq_nonneg _,fun u v => ?_⟩
  rw [smul_apply,inner_smul_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),mul_apply_eq_comp,←ContinuousLinearMap.adjoint_inner_left,
    ←ContinuousLinearMap.star_eq_adjoint,ad_star h.hermitian,spin_star N ha,
    neg_apply,inner_neg_left,norm_neg]
  apply (inv_mul_le_iff₀ (show (0:ℝ)<N by positivity)).mpr
  refine (norm_inner_le_norm _ _).trans ?_
  linarith only [h.collective ha u,h.collective ha v,
    sq_nonneg (‖ad T (halfSpin N A) u‖-‖ad T (halfSpin N A) v‖)]

theorem ad_bilinear {U : Op N} {A' B' : Single} {c d : ℂ}
    (h₁ : ∀ i : Fin N, ad U (site A i) = c • site A' i)
    (h₂ : ∀ i : Fin N, ad U (site B i) = d • site B' i) (W : Mat N) :
    ad U (bilinear A B W) = c • bilinear A' B W + d • bilinear A B' W := by
  simp only [bilinear,map_sum,map_smul,ad_mul,h₁,h₂,smul_sum,
    GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,smul_add,←sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by module

theorem LocalTorque.rotated (h : LocalTorque W T a) (hs : W.IsSymm) (ha : Axis A)
    (hb : Axis B) (hc : Axis C) :
    FormBound W (ad T (ad (halfSpin N C) (bilinear A B W))) (4*a) := by
  obtain ⟨A',c,ha',h₁,hA⟩ := spin_site N hc ha
  obtain ⟨B',d,hb',h₂,hB⟩ := spin_site N hc hb
  rw [ad_bilinear hA hB,map_add,map_smul,map_smul]
  refine (((h.single_form hs ha' hb).scale c).add ((h.single_form hs ha hb').scale d)).mono ?_
  linarith only [mul_le_mul_of_nonneg_right h₁ h.nonneg,mul_le_mul_of_nonneg_right h₂ h.nonneg]

theorem second_collective (hw : Profile W) (ha : Axis A) (hb : Axis B) (hc : Axis C) (r : ℝ) :
    let T := (r:ℂ) • Sharp.cross A B W
    FormBound W (ad T (ad T (halfSpin N C))) (2*(3*|r|)^2) := by
  let T := (r:ℂ) • Sharp.cross A B W
  have h := cross_local hw ha hb r
  change FormBound W (ad T (ad T (halfSpin N C))) _
  rw [ad_left T (halfSpin N C),map_neg]
  apply FormBound.neg
  have hh : ad (halfSpin N C) T = (r:ℂ) • (((1/2:ℝ):ℂ) •
      (ad (halfSpin N C) (bilinear A B W) + ad (halfSpin N C) (bilinear B A W))) := by
    unfold T
    rw [Sharp.cross,map_smul,map_smul,map_add]
  rw [hh,map_smul,map_smul,map_add]
  refine ((((h.rotated hw.symm ha hb hc).add
    (h.rotated hw.symm hb ha hc)).real_scale (1/2)).real_scale r).mono ?_
  rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith only [sq_nonneg |r|]

end Squeezing.WeightedTorque
