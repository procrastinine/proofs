module

public import Squeezing.GraphEnergySharpEstimate

@[expose] public section

/-!
# A symmetric mixed spin component

A real spatial matrix with a common row sum splits into a uniform part
and a centered one. We use the same splitting for the diagonal spin
components and for a symmetrized product of two different components.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {A B : Single} {σ : Op N} {T U W x y z : Mat N}
  {D E a b c r u J q δ η : ℝ}

def cross (A B : Single) (W : Mat N) :=
  ((1/2:ℝ):ℂ) • (bilinear A B W + bilinear B A W)

theorem bilinear_star (ha : Axis A) (hb : Axis B) (hs : W.IsSymm) :
    star (bilinear A B W) = bilinear B A W := by
  simp only [bilinear,star_sum_op]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [star_smul (W j i:ℂ) (site A j * site B i),star_mul (site A j) (site B i),
    ha.site_star,hb.site_star,Complex.star_def,Complex.conj_ofReal,hs.apply i j]

theorem cross_symmetric (ha : Axis A) (hb : Axis B) (hs : W.IsSymm) :
    (cross A B W).toLinearMap.IsSymmetric := by
  refine scalar_symmetric ?_ _
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  change star (bilinear A B W + bilinear B A W) = _
  rw [star_add (bilinear A B W) (bilinear B A W),bilinear_star ha hb hs,
    bilinear_star hb ha hs,add_comm]

theorem cross_cost (ha : Axis A) (hb : Axis B) (h : Local W D) :
    Cost (cross A B W) (8*D) := by
  have hh := ((cost_bilinear ha hb h).add (cost_bilinear hb ha h)).scale_pos
    (by norm_num : (0:ℝ) ≤ 1/2)
  exact hh.mono (by linarith)

theorem bilinear_scale (A B : Single) (W : Mat N) (r : ℝ) :
    bilinear A B (r • W) = (r:ℂ) • bilinear A B W := by
  simp only [bilinear,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    Finset.smul_sum,smul_smul]

theorem cross_scale (A B : Single) (W : Mat N) (r : ℝ) :
    cross A B (r • W) = (r:ℂ) • cross A B W := by
  rw [cross,cross,bilinear_scale,bilinear_scale]
  module

theorem cross_zero (A B : Single) (N : ℕ) : cross A B (0:Mat N) = 0 := by
  rw [←zero_smul ℝ (0:Mat N),cross_scale,Complex.ofReal_zero]
  apply ContinuousLinearMap.ext
  intro v
  simp

theorem present_local (h : Local T D) (hn : 0 < N) (r : ℝ) :
    Local (r • uniform N + T) (|r| + D) := by
  refine ⟨((uniform_symm N).smul r).add h.symm,fun i => ?_⟩
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,uniform_apply]
  refine (Finset.sum_le_sum fun j _ => abs_add_le _ _).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)⁻¹)]
  exact add_le_add (by field_simp; exact le_refl _) (h.row i)

theorem local_mono (h : Local T D) (he : D ≤ E) : Local T E :=
  ⟨h.symm,fun i => (h.row i).trans he⟩

theorem four_cost (ha : Axis A) (hx : Local x D) (hy : Local y D) (hz : Local z D)
    (hw : Local W D) :
    Cost (V x y z + cross A Z W) (32*D) := by
  rw [show 32*D = 24*D+8*D by ring]
  exact (cost_V hx hy hz).add (cross_cost ha z_axis hw)

def energy (x y z W : Mat N) (A : Single) (σ : Op N) :=
  classicalValue σ x y z + coupling W (mag σ A) (mag σ Z)/4

theorem four_stability (hn : 0 < N) (ha : A = X ∨ A = Y) (hc : Support u J q)
    (hx : Stiff x J δ) (hy : Stiff y J δ) (hz : Stiff z J δ)
    (hs : W.IsSymm) (hη : 0 ≤ η) (hp : Stiff W 0 (-η)) (hm : Stiff (-W) 0 (-η)) :
    Stability (energy x y z W A) u (δ-η/2) (N*q) := by
  intro ι _ v k hv σ d
  have hh := classical_with_extra hn d hc hx hy hz hv (single_cross_extra hn σ ha hs hη hp hm)
  rw [energy,SharpPressure.shortfall]
  linarith only [hh]

structure Centered (T : Mat N) (D : ℝ) : Prop extends Local T D where
  center : ∀ i, ∑ j, T i j = 0

end Squeezing.GraphEnergy.Sharp
