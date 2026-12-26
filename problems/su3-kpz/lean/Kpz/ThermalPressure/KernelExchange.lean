import Kpz.ThermalPressure.KernelDistance
import Kpz.Profile.WaveContactMatrix
import Kpz.Yangian.QuadraticGate
import Kpz.Yangian.PolynomialGate

/-!
# The exchange of two rectangular registers in its two normalizations

The exchange of two rectangular registers was obtained in one place from the
Casimir energies of the components of their product, and in another place from
the quadratic relation of the spin matrices of a rectangle. Both exchange the
same pair of rational matrices over a fundamental spin. The estimates of the
normalized Hilbert-Schmidt norm that were proved for the second description
are therefore available for the first one.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState.Fusion Kpz.ThermalDefect Kpz.ThermalDefect.Slots
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule
open scoped Kronecker

namespace Kpz.ThermalPressure.Kernel

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {n d a s b t : ℕ} [NeZero d]
  {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)

/-- The rational matrix of a rectangle over a fundamental spin is a gate. -/
theorem real_gate_at (R : RectangleModule ι d a s) (ha : a ≤ d) (ha₀ : 1 ≤ a) (u : ℝ) :
    GateAt (unitScale (R.aux S hS ha)) (unitScale S.V) u (R.realGate S hS ha ha₀ u).R := by
  have hq : flatten R.centered * flatten R.centered =
      (((halfWidth a s)^2 : ℝ) : ℂ) • (1 : PairM ι (Fin d)) := by
    rw [← R.zof S hS ha]; exact R.zof_square S hS ha
  have he := (rectangle_shift hS R ha).exchange hq (u:ℂ) 0
  have hr : (R.realGate S hS ha ha₀ u).R = ((Real.sqrt (u^2 + halfWidth a s ^2))⁻¹ : ℂ) •
      (((u:ℂ)-0) • (1 : PairM ι (Fin d)) + Complex.I • flatten R.centered) := by
    rw [R.realGate_R S hS ha ha₀ u,Rof,R.zof S hS ha,sub_zero]
  rw [hr]
  apply Kpz.ThermalRegister.Intertwines.real
  refine ⟨fun e => (he.spin e).smul_left _,fun e => ?_⟩
  have ho := he.order e
  rw [zero_smul,add_zero] at ho
  rw [smul_mul_assoc,mul_smul_comm]
  exact congrArg _ ho

omit [Nonempty ι] [NeZero d] in
lemma polynomial_factor (X : Matrix (Fin d) (Fin d) (Mat ι)) (u : ℂ) :
    PolyMatrix (fun z => flatten (spectralFactor X u z)) := by
  have he : (fun z => flatten (spectralFactor X u z)) =
      fun z => (z+u) • (1 : PairM ι (Fin d)) + Complex.I • flatten X := by
    funext z
    rw [spectralFactor,map_add,map_smul,map_smul,map_one]
  rw [he]
  exact ((PolyMatrix.const _).smul (PolyScalar.id.add (PolyScalar.const u))).add
    (PolyMatrix.const _)

omit [Nonempty ι] [NeZero d] in
lemma factor_map {μ : Type} [Fintype μ] [DecidableEq μ] (f : Mat ι →ₐ[ℂ] Mat μ)
    (X : Matrix (Fin d) (Fin d) (Mat ι)) (u z : ℂ) :
    spectralFactor (f.mapMatrix X) u z = f.mapMatrix (spectralFactor X u z) := by
  simp only [spectralFactor,map_add,map_smul,map_one]

lemma real_gate_factor (R : RectangleModule ι d a s) (ha : a ≤ d) (ha₀ : 1 ≤ a) (x w : ℝ) :
    flatten (spectralFactor R.centered x w) =
      ((Real.sqrt ((x-(-w))^2 + halfWidth a s ^2) : ℝ) : ℂ) • (R.realGate S hS ha ha₀ (x-(-w))).R := by
  rw [R.realGate_R S hS ha ha₀,R.rof S hS ha,smul_smul,mul_inv_cancel₀,one_smul]
  · rw [spectralFactor,spectralFactor]
    push_cast
    rw [sub_neg_eq_add,zero_add,add_comm (x:ℂ)]
  · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (positive_denom ha₀ _ s)).ne'

/-- The exchange of two rectangles at a real difference of rapidities. -/
def exchangeAt (R : RectangleModule ι d a s) (W : RectangleModule κ d b t)
    (ha : a ≤ d) (hb : b ≤ d) (u : ℝ) : PairM ι κ :=
  (spectrum R W hS ha hb).op ((chart R W hS ha hb).raw u)

variable (R : RectangleModule ι d a s) (W : RectangleModule κ d b t)
    (ha : a ≤ d) (hb : b ≤ d) (ha₀ : 1 ≤ a) (hb₀ : 1 ≤ b)

lemma exchangeAt_unitary (u : ℝ) :
    exchangeAt hS R W ha hb u ∈ unitaryGroup (ι × κ) ℂ :=
  mem_unitaryGroup_iff'.mpr ((spectrum R W hS ha hb).op_unitary (Channel.unit _ u)).1

lemma exchangeAt_top (u : ℝ) :
    exchangeAt hS R W ha hb u *ᵥ pairVector R.ξ W.ξ = pairVector R.ξ W.ξ := by
  have h₁ : (chart R W hS ha hb).raw u (root R W) = 1 := by
    simp only [Coordinates.raw,at_root,Finset.range_zero,Finset.prod_empty,Finset.prod_const_one]
  have h₂ := (spectrum R W hS ha hb).op_right ((chart R W hS ha hb).raw u) (root R W)
  rw [h₁,one_smul] at h₂
  have h₃ := congrArg (fun M => M *ᵥ pairVector R.ξ W.ξ) h₂
  rwa [← mulVec_mulVec,fixed R W hS ha hb] at h₃

include ha₀ hb₀ in
/-- Both descriptions give the same exchange of two rectangles. -/
theorem exchangeAt_exchanges (x y : ℝ) :
    (R.evaluation ha).Exchanges (W.evaluation hb) x y
      ⟨exchangeAt hS R W ha hb (x-y),exchangeAt_unitary hS R W ha hb (x-y)⟩ := by
  refine ⟨exchangeAt_top hS R W ha hb _,fun z => flatten_intertwines_pair ?_⟩
  let M := exchangeAt hS R W ha hb (x-y)
  let F (z : ℂ) := flatten (spectralFactor ((auxHom ι κ).mapMatrix R.centered) x z)
  let H (z : ℂ) := flatten (spectralFactor ((siteHom ι κ).mapMatrix W.centered) y z)
  have hF : PolyMatrix (fun z => rA (F z)) :=
    (polynomial_factor _ _).map (rA : _ ≃ₐ[ℂ] _).toLinearMap
  have hH : PolyMatrix (fun z => rA (H z)) :=
    (polynomial_factor _ _).map (rA : _ ≃ₐ[ℂ] _).toLinearMap
  have hc : PolyMatrix (fun _ : ℂ => (emb12 M : Matrix (ι × κ × Fin d) (ι × κ × Fin d) ℂ)) :=
    PolyMatrix.const _
  change emb12 M * rA (flatten (_ * _)) = rA (flatten (_ * _)) * emb12 M
  simp only [map_mul]
  refine (hc.mul (hF.mul hH)).axis ((hH.mul hF).mul hc) (fun w => ?_) z
  have hE := Kpz.Yangian.yang_baxter (L := fun u => exchangeAt hS R W ha hb u)
    (R := fun u => (R.realGate S hS ha ha₀ u).R) (T := fun u => (W.realGate S hS hb hb₀ u).R)
    ((spectrum R W hS ha hb).op_continuous (Channel.raw_continuous (phases R W hS ha hb)))
    (R.continuous_realGate S hS ha ha₀) (W.continuous_realGate S hS hb hb₀)
    (fun u => (spectrum R W hS ha hb).gate_iff.mpr (Channel.raw_ratio (matches_chart R W hS ha hb) u))
    (real_gate_at hS R ha ha₀) (real_gate_at hS W hb hb₀) x y (-w)
  rw [sub_neg_eq_add,sub_neg_eq_add] at hE
  have h₁ : rA (F w) = ((Real.sqrt ((x-(-w))^2 + halfWidth a s ^2) : ℝ) : ℂ) •
      emb13 (κ:=κ) (R.realGate S hS ha ha₀ (x+w)).R := by
    change rA (flatten (spectralFactor ((auxHom ι κ).mapMatrix R.centered) x w)) = _
    rw [factor_map,flatten_cross,real_gate_factor hS R ha ha₀,sub_neg_eq_add]
    exact map_smul (emb13Hom ι κ (Fin d)) _ _
  have h₂ : rA (H w) = ((Real.sqrt ((y-(-w))^2 + halfWidth b t ^2) : ℝ) : ℂ) •
      emb23 (ι:=ι) (W.realGate S hS hb hb₀ (y+w)).R := by
    change rA (flatten (spectralFactor ((siteHom ι κ).mapMatrix W.centered) y w)) = _
    rw [factor_map,flatten_last,real_gate_factor hS W hb hb₀,sub_neg_eq_add]
    exact map_smul (emb23Hom ι κ (Fin d)) _ _
  rw [h₁,h₂]
  simp only [Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc]
  rw [smul_comm]
  exact congrArg _ (congrArg _ hE)

end Kpz.ThermalPressure.Kernel
