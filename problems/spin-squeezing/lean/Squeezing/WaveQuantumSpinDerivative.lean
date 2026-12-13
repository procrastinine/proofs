module

public import Squeezing.WaveQuantumSpinElement

@[expose] public section

/-!
# The Duhamel derivative for two perturbed input paths
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open WaveLocalization Filter
open scoped Topology InnerProductSpace
open Complex (I)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι] {A : Spins ι (E →L[ℂ] E)} {G : Bonds ι}
variable {s t ε K : ℝ}

open NormedSpace

omit [CompleteSpace E] in
theorem apply_operator {O : ℝ → E →L[ℂ] E} {D : E →L[ℂ] E} {v : ℝ → E} {w : E}
    (hO : HasDerivAt O D t) (hv : HasDerivAt v w t) :
    HasDerivAt (fun u => O u (v u)) (D (v t)+O t w) t := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  exact (R.hasFDerivAt.comp_hasDerivAt t hO).clm_apply hv

theorem reverse_field (Z B : E →L[ℂ] E) (t u : ℝ) :
    HasDerivAt (fun w => conjugate Z (t-w) B) (bracket (conjugate Z (t-u) B) Z) u := by
  have hf : HasDerivAt (fun w => evolve Z (t-w)) (-(Z*evolve Z (t-u))) u := by
    have hh := (hasDerivAt_exp_smul_const' Z (t-u)).scomp u ((hasDerivAt_id' u).const_sub t)
    rw [neg_one_smul] at hh
    exact hh
  have hb : HasDerivAt (fun w => evolve Z (-(t-w))) (evolve Z (-(t-u))*Z) u := by
    simp only [neg_sub]
    have hh := (hasDerivAt_exp_smul_const Z (u-t)).scomp u ((hasDerivAt_id' u).sub_const t)
    rw [one_smul] at hh
    exact hh
  have hv := (hf.mul_const B).mul hb
  change HasDerivAt (fun w => conjugate Z (t-w) B)
    (-(Z*evolve Z (t-u))*B*evolve Z (-(t-u))+evolve Z (t-u)*B*(evolve Z (-(t-u))*Z)) u at hv
  convert hv using 1
  simp only [conjugate_apply,bracket,neg_mul,mul_assoc]
  abel

theorem reverse_product (s : ℝ) (G : Bonds ι) (A : Spins ι (E →L[ℂ] E))
    (t u : ℝ) (xs : List (ι × Axis)) :
    HasDerivAt (fun w => product (solution s G A (t-w)) xs)
      (bracket (product (solution s G A (t-u)) xs) (generator s G A)) u :=
  word_derivative (a:=fun w (i : ι × Axis) => solution s G A (t-w) i.1 i.2) xs
    (fun _ => reverse_field _ _ _ _)

def drift (Z : E →L[ℂ] E) (x : E) (q : ι → ι → E) := -(Z x)-I • (∑ i, ∑ j, q i j)

theorem skew_form {Z : E →L[ℂ] E} (hz : star Z = -Z) (x y : E) :
    ⟪Z x,y⟫_ℂ = -⟪x,Z y⟫_ℂ := by
  rw [←ContinuousLinearMap.adjoint_inner_right,←ContinuousLinearMap.star_eq_adjoint,
    hz,neg_apply,inner_neg_right]

theorem cancellation {Z : E →L[ℂ] E} (hz : star Z = -Z) (O : E →L[ℂ] E)
    (x y : E) (q r : ι → ι → E) :
    ⟪x,bracket O Z y+O (drift Z y r)⟫_ℂ+⟪drift Z x q,O y⟫_ℂ =
      I*response O x y q r := by
  simp only [bracket,drift,sub_apply,mul_apply_eq_comp,map_sub,map_neg,map_smul,
    inner_add_right,inner_sub_right,inner_neg_right,inner_smul_right,inner_sub_left,
    inner_neg_left,inner_smul_left,Complex.conj_I,skew_form hz,response,
    sum_sub_distrib,sum_inner,map_sum,inner_sum]
  ring

theorem element_derivative {Z : E →L[ℂ] E} {O : ℝ → E →L[ℂ] E} (hz : star Z = -Z)
    {x y : ℝ → E} {q r : ι → ι → E}
    (hO : HasDerivAt O (bracket (O t) Z) t)
    (hx : HasDerivAt x (drift Z (x t) q) t) (hy : HasDerivAt y (drift Z (y t) r) t) :
    HasDerivAt (fun u => ⟪x u,O u (y u)⟫_ℂ) (I*response (O t) (x t) (y t) q r) t := by
  rw [←cancellation hz]
  exact hx.inner ℂ (apply_operator hO hy)

end Spin
end Squeezing.WaveQuantum
