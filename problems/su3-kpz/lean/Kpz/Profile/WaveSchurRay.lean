module

public import Kpz.Profile.WaveSchurPhase
public import Kpz.Profile.WaveSchurDifferential
public import Kpz.Profile.WaveSchurProducts

/-!
# Scaling the offset and the two transfer matrices
-/

@[expose] public section

noncomputable section

open Real Filter Set Finset
open scoped Topology

namespace Kpz.Profile.Schur

open Axis


structure Ray {ι : Type*} (A : Zoom ι) (y : ℝ) where
  t : ι → ℝ
  nonneg : ∀ i, 0 ≤ t i
  limit : Tendsto (fun i => (A.grid i).tilt (t i)) A.U (𝓝 y)

namespace Ray

open Zoom
variable {ι : Type*} {A : Zoom ι} {y : ℝ} (B : Ray A y)

/-- Constant scaled tilt on any sequence of shrinking meshes. -/
def fixed (A : Zoom ι) (hy : 0 ≤ y) : Ray A y where
  t i := y*(A.grid i).h/2
  nonneg i := div_nonneg (mul_nonneg hy (A.grid i).pos.le) (by norm_num)
  limit := by
    refine tendsto_const_nhds.congr' (.of_forall fun i => ?_)
    have hh := (A.grid i).pos
    unfold Mesh.tilt
    field_simp

def cap (y : ℝ) := |y|+1

lemma eventually_bounded : ∀ᶠ i in A.U, (A.grid i).TiltBound (B.t i) (cap y) := by
  have he := A.fine.const_mul (cap y+1)
  rw [mul_zero] at he
  have hc : y < cap y := by unfold cap; linarith only [le_abs_self y]
  filter_upwards [B.limit.eventually_lt_const hc,he.eventually_lt_const
    (by norm_num : (0:ℝ) < 1/2)] with i hi hj
  exact ⟨B.nonneg i,hi.le,hj.le⟩

lemma ratio : Tendsto (fun i => B.t i / (A.grid i).h) A.U (𝓝 (y/2)) := by
  refine (B.limit.div_const 2).congr' (.of_forall (fun i => ?_))
  unfold Mesh.tilt
  ring

lemma shrinks : Tendsto B.t A.U (𝓝 0) := by
  have he := B.ratio.mul A.fine
  rw [mul_zero] at he
  exact he.congr' (.of_forall fun i => div_mul_cancel₀ _ (A.grid i).pos.ne')

lemma exponential : Tendsto (fun i => exp (B.t i)) A.U (𝓝 1) := by
  simpa [Function.comp_def] using (continuous_exp.continuousAt.tendsto.comp B.shrinks)

lemma inverse : Tendsto (fun i => (exp (B.t i))⁻¹) A.U (𝓝 1) := by
  simpa using B.exponential.inv₀ one_ne_zero

lemma exp_limit {u f : ι → ℝ} {a : ℝ} (hu : Tendsto u A.U (𝓝 0))
    (hf : Tendsto (fun i => u i / f i) A.U (𝓝 a)) :
    Tendsto (fun i => (exp (u i)-1)/f i) A.U (𝓝 a) := by
  have hp := hasDerivAt_exp 0
  have hd := (continuousAt_dslope_same.mpr hp.differentiableAt).tendsto.comp hu
  rw [dslope_same,hp.deriv,exp_zero] at hd
  have ht := hf.mul hd
  rw [mul_one] at ht
  refine ht.congr' (.of_forall fun i => ?_)
  have he := sub_smul_dslope exp 0 (u i)
  rw [sub_zero,smul_eq_mul,exp_zero] at he
  rw [Function.comp_apply,div_mul_eq_mul_div,he]

lemma drift_forward : A.Shows (fun i _ => (exp (B.t i)-1)/(A.grid i).h)
    (fun _ => y/2) := Shows.constant (exp_limit B.shrinks B.ratio)

lemma drift_backward : A.Shows (fun i _ => ((exp (B.t i))⁻¹-1)/(A.grid i).h)
    (fun _ => -(y/2)) := by
  have hu : Tendsto (fun i => -B.t i) A.U (𝓝 0) := by simpa using B.shrinks.neg
  have he := exp_limit (f:=fun i => (A.grid i).h) hu
    (show Tendsto (fun i => -B.t i / (A.grid i).h) A.U (𝓝 (-(y/2))) by
      simpa only [neg_div] using B.ratio.neg)
  simpa only [exp_neg] using Shows.constant (A:=A) he

lemma radius_limit (A : Zoom ι) :
    A.Shows (fun i n => (1-(A.grid i).r n)/(A.grid i).h) (fun _ => 0) := by
  intro x n hn
  have hh := A.limits_q.next x n hn
  have he := A.fine.mul (hh.pow 2)
  rw [zero_mul] at he
  refine squeeze_zero' ?_ ?_ he
  · exact .of_forall (fun i => div_nonneg (sub_nonneg.mpr ((A.grid i).r_le _)) (A.grid i).pos.le)
  refine .of_forall fun i => ?_
  let M := A.grid i
  change (1-M.r (n i))/M.h ≤ M.h*M.q (n i+1)^2
  rw [div_le_iff₀ M.pos,show M.h*M.q (n i+1)^2*M.h = (M.h*M.q (n i+1))^2 by ring,
    Mesh.coefficient]
  have hg := M.r_sq (n i)
  nlinarith only [hg,M.r_pos (n i),M.r_le (n i)]

end Ray

end Kpz.Profile.Schur
