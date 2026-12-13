module

public import Squeezing.WeightedTorqueCollective

@[expose] public section

/-!
# The uniform and total interaction

Expanding the second derivative of a spin square produces two terms
with the average spin and one with the square of its derivative.
Combining their bounds with those of the nonuniform part yields a
size-independent estimate for every same-axis interaction.
-/

noncomputable section
namespace Squeezing.WeightedTorque

open ChainOperators GuardHilbert GraphEnergy HybridCasimir SpinTraces OAT
open GraphDynamics TowerIdentity
open Finset
open scoped InnerProductSpace

variable {N : ℕ} {W P : Mat N} {A B C : Single} {T : Op N} {a b : ℝ}

theorem expand_uniform (T : Op N) (C : Single) :
    let S := halfSpin N C
    let S' := ad T S
    let S'' := ad T S'
    let M := spinMean N C
    let R := (((N:ℝ)⁻¹:ℝ):ℂ) • (S'*S')
    ad T (ad T (component C (uniform N))) = (S''*M+M*S'')+(R+R) := by
  dsimp only
  rw [component_uniform,sq,map_smul,map_smul,ad_mul,map_add,ad_mul,ad_mul,spinMean,
    GibbsSymmetry.mul_scalar,GibbsSymmetry.scalar_mul]
  simp only [smul_add]
  abel

theorem uniform_form (hn : 0 < N) (hw : Profile W) (ha : Axis A) (hb : Axis B)
    (hc : Axis C) (r : ℝ) :
    let T := (r:ℂ) • Sharp.cross A B W
    FormBound W (ad T (ad T (component C (uniform N)))) (54*(3*|r|)^2) := by
  have h := second_collective hw ha hb hc r
  have hm := (cross_local hw ha hb r).squared hn hc
  dsimp only at h ⊢
  rw [expand_uniform]
  exact (((h.right_mean hn hc).add (h.left_mean hn hc)).add (hm.add hm)).mono (by linarith)

theorem component_form (hn : 0 < N) (hw : Profile W) (ha : Axis A) (hb : Axis B)
    (hc : Axis C) (r : ℝ) :
    let T := (r:ℂ) • Sharp.cross A B W
    FormBound W (ad T (ad T (component C (W + uniform N)))) (66*(3*|r|)^2) := by
  dsimp only
  rw [component_add,map_add,map_add]
  exact (((cross_local hw ha hb r).double_form hw hc hc).add
    (uniform_form hn hw ha hb hc r)).mono (by linarith)

theorem component_scaled (hn : 0 < N) (hw : Profile W) (ha : Axis A) (hb : Axis B)
    (hc : Axis C) (r J : ℝ) :
    let T := (r:ℂ) • Sharp.cross A B W
    FormBound W (ad T (ad T (component C (J • (W + uniform N))))) (|J| *(66*(3*|r|)^2)) := by
  dsimp only
  rw [component_scale,map_smul,map_smul]
  exact (component_form hn hw ha hb hc r).real_scale J

def curvature (J Jz β r : ℝ) := |β| *33*(2*|J|+|Jz|)*(3*|r|)^2

theorem curvature_nonneg (J Jz β r : ℝ) : 0 ≤ curvature J Jz β r := by
  unfold curvature
  positivity

theorem xxz_form (hn : 0 < N) (hw : Profile W) (ha : Axis A) (hb : Axis B)
    (J Jz β r : ℝ) :
    let T := (r:ℂ) • Sharp.cross A B W
    let G := ((-β:ℝ):ℂ) • xxz 0 J Jz (W + uniform N)
    FormBound W (ad T (ad T G)) (curvature J Jz β r) := by
  dsimp only
  rw [xxz,zero_sub,V]
  simp only [map_smul,map_neg,map_add]
  have hx := component_scaled hn hw ha hb x_axis r J
  have hy := component_scaled hn hw ha hb y_axis r J
  have hz := component_scaled hn hw ha hb z_axis r Jz
  refine (((((hx.add hy).add hz).real_scale (1/2)).neg).real_scale (-β)).mono ?_
  rw [abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/2),curvature]
  exact le_of_eq (by ring)

end Squeezing.WeightedTorque
