import Kpz.YangianBoundary.EdgeLimit

/-!
# Zero-field cancellation at the open end

Global invariance holds on the actual finite interval. By covariance
of the end observable its expectation vanishes already before a
limit is taken.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic Kpz.Experiment

variable {N d L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (μ : ℝ)

variable [NeZero L] (x : Flows)

lemma plain_comm (x : Flows) (b : Fin N) :
    Commute (interaction Q (plain L) x) (charge (V.T b)) := by
  simpa only [V.act_single_smul,Complex.ofReal_one,one_smul] using
    interaction_spin Q (plain L) x (Pi.single b 1)

omit [NeZero d] in
def faceMap (L : ℕ) [NeZero L] (x : Flows) : One d →ₗ[ℂ] ChainOp d L :=
  ((x 0:ℂ) • (LinearMap.id : Module.End ℂ (ChainOp d L)) -
    (-Complex.I) • adM (interaction Q (plain L) (lower x))).comp (locL 0)

omit [NeZero d] in
lemma face_apply (A : One d) : faceMap Q L x A = face Q L x A :=
  (endpoint_linear Q (plain L) x (loc 0 A)).symm

lemma nested_ad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X H : Matrix ι ι ℂ} (h : Commute X H) (A : Matrix ι ι ℂ) :
    adM X (adM A H) = adM (adM X A) H := by
  change X * (A*H-H*A) - (A*H-H*A)*X = (X*A-A*X)*H - H*(X*A-A*X)
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub,← Matrix.mul_assoc X H,
    h.eq, Matrix.mul_assoc A X,h.eq]
  noncomm_ring

lemma face_invariant (b : Fin N) (A : One d) :
    adM (charge (V.T b)) (faceMap Q L x A) = faceMap Q L x (adM (V.T b) A) := by
  rw [face_apply,face_apply,face,face,endpoint,endpoint,← total_ad]
  simp only [map_add,← Complex.coe_smul,map_smul]
  rw [nested_ad (plain_comm Q (L:=L) (lower x) b).symm]
  rfl

theorem face_zero (w : Fin N → ℝ) :
    gibbs (interaction Q (plain L) x) 1 (face Q L x (V.act w)) = 0 := by
  rw [← face_apply]
  exact gibbs_equivariant (plain_comm Q x) (faceMap Q L x) (face_invariant Q x) w 1

theorem edge_zero (w : Fin N → ℝ) : edge Q v x (V.act w) 0 = 0 := by
  refine tendsto_nhds_unique (edge_limit Q v 0 x _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  let _ : NeZero n := ⟨hn.ne'⟩
  simp only [edgeCurve_eq,edgeMean,openH,field,neg_zero,zero_smul,zero_add,face_zero,Complex.zero_re]

theorem edge_basis_zero (b : Fin N) : edge Q v x (V.T b) 0 = 0 := by
  simpa only [V.act_single_smul,Complex.ofReal_one,one_smul] using
    edge_zero Q v x (Pi.single b 1)

omit [NeZero d] in
lemma face_direction (A : Fin N → ℝ) :
    face Q L x (V.act A) = ∑ b, (A b:ℂ) • face Q L x (V.T b) := by
  simp only [← face_apply,Rep.act,map_sum,map_smul]

theorem edge_direction (w : Fin N → ℝ) :
    edge Q v x (V.act w) μ = ∑ b, w b * edge Q v x (V.T b) μ := by
  have h := tendsto_finsetSum univ (fun b _ => (edge_limit Q v μ x (V.T b)).const_mul (w b))
  refine tendsto_nhds_unique (edge_limit Q v μ x (V.act w)) (h.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  let _ : NeZero n := ⟨hn.ne'⟩
  simp only [edgeCurve_eq,edgeMean,face_direction,gibbs_sum,gibbs_smul,
    Complex.re_sum,Complex.re_ofReal_mul]

end Kpz.Yangian.BoundaryRow
