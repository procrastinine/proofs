import Kpz.YangianBoundary.ReferenceState

/-!
# The paired spin at the open boundary

After the scalar part has been removed, the leading coefficient is a
sum of products. Each term pairs the polarization of the independent
spin with a local observable at the physical end.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic Kpz.Experiment

variable {N d L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (μ : ℝ)

def face (L : ℕ) [NeZero L] (x : Flows) (A : One d) :=
  endpoint Q (plain L) x (loc 0 A)

def polarization (V : Rep G (Fin d)) (v : Fin N → ℝ) (A : One d) (μ : ℝ) : ℝ :=
  (gibbs ((-μ) • V.act v) 1 A).re

def edgeMean (L : ℕ) [NeZero L] (x : Flows) (A : One d) (μ : ℝ) : ℝ :=
  (gibbs (openH Q v μ L x) 1 (face Q L x A)).re

omit [NeZero d] in
lemma endpoint_linear {p : Fin L} (l : Word p) (x : Flows) (A : ChainOp d L) :
    endpoint Q l x A = ((x 0:ℂ) • (LinearMap.id : Module.End ℂ (ChainOp d L)) -
      (-Complex.I) • adM (interaction Q l (lower x))) A := by
  change x 0 • A + (-Complex.I) • (A * interaction Q l (lower x) -
    interaction Q l (lower x) * A) = (x 0:ℂ) • A -
    (-Complex.I) • (interaction Q l (lower x) * A - A * interaction Q l (lower x))
  rw [Complex.coe_smul,← neg_sub,smul_neg,← sub_eq_add_neg]

omit [NeZero d] in
lemma endpoint_one {p : Fin L} (l : Word p) (x : Flows) :
    endpoint Q l x 1 = (x 0:ℂ) • 1 := by
  simp [endpoint,adM,Complex.coe_smul]

lemma face_star (L : ℕ) [NeZero L] (x : Flows) {A : One d} (ha : Aᴴ = A) :
    (face Q L x A)ᴴ = face Q L x A := by
  simp only [face,endpoint,adM,LinearMap.sub_apply,LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply,conjTranspose_add,conjTranspose_sub,conjTranspose_mul,
    conjTranspose_loc,conjTranspose_smul,ha,star_trivial,interaction_star,
    ← starRingEnd_apply,map_neg,Complex.conj_I,neg_neg]
  rw [← neg_sub,smul_neg,neg_smul]

lemma raised_product (L : ℕ) [NeZero L] (x : Flows) (A B : One d) :
    endpoint Q (raised L) x (pair (raised_ne L) (A ⊗ₖ B)) =
      loc 0 B * padL d 0 (L+1) 1 L (face Q L x A) := by
  let a := loc (liftSite L 0) A
  let b := loc (0:Fin (L+1)) B
  let H := padL d 0 (L+1) 1 L (interaction Q (plain L) (lower x))
  have h : 1+L ≤ L+1 := by omega
  have e : padL d 0 (L+1) 1 L (loc 0 A) = a :=
    padL_loc h 0 0 _ (by simp [liftSite,NeZero.pos L]) A
  have c : b * H = H * b :=
    (commute_separate (loc_before (0:Fin (L+1)) B) (pad_after _)).eq
  rw [pair_kron,loc_comm (raised_ne L),endpoint,raised_pad,face,endpoint]
  simp only [adM,LinearMap.sub_apply,LinearMap.mulLeft_apply,LinearMap.mulRight_apply,
    ← Complex.coe_smul,map_add,map_sub,map_smul,padL_mul h,e, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_sub]
  simp only [b,H] at c
  rw [← Matrix.mul_assoc _ _ (loc _ A),← c]
  simp only [a,Matrix.mul_assoc]

lemma leading_paired (L : ℕ) [NeZero L] (x : Flows) :
    leading Q L x = (∑ b, loc 0 (V.T b) * padL d 0 (L+1) 1 L (face Q L x (V.T b))) -
      (Q.S.pair.x Q.root:ℂ) • ((x 0:ℂ) • (1:Obs d (L+1))) := by
  rw [leading,shiftedPair,pairX,map_sub,map_smul,map_one,map_sum,endpoint_linear,
    map_sub,map_smul,map_sum]
  simp only [← endpoint_linear,endpoint_one,raised_product]

lemma leading_mean (L : ℕ) [NeZero L] (x : Flows) :
    (gibbs (reference Q v μ L x) 1 (leading Q L x)).re =
      (∑ b, polarization V v (V.T b) μ * edgeMean Q v L x (V.T b) μ) -
        Q.S.pair.x Q.root * x 0 := by
  rw [leading_paired,gibbs_sub,gibbs_sum,gibbs_smul,gibbs_smul,
    gibbs_one _ _ (reference_star ..),mul_one,Complex.sub_re,Complex.re_ofReal_mul,
    Complex.ofReal_re,Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  have h : ((-μ) • V.act v)ᴴ = (-μ) • V.act v := by
    rw [conjTranspose_smul,star_trivial,V.act_herm]
  have g := Kpz.ThermalTransport.gibbs_star _ (V.T b) 1 h
  rw [V.herm,Complex.conj_eq_iff_im] at g
  rw [reference_product,Complex.mul_re,g,zero_mul,sub_zero]
  rfl

end Kpz.Yangian.BoundaryRow
