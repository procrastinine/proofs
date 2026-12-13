module

public import Kpz.Profile.WaveSchurGeometry
public import Kpz.Profile.WavePainleveIdentification

/-!
# Convergence at fixed spatial offsets in the comparison interval
-/

@[expose] public section

noncomputable section

open Real Set Filter
open scoped Topology

namespace Kpz.Profile.Schur.Rectangle

open UniformColour.Certificate UniformColour.Certificate.Square

variable {x u : ℝ}


open ComplexKernel
open Painleve (ReferenceIntegral)

def offsetLog (x u : ℝ) := (log (1+x*u/2) - log (1-x*u/2))/2

lemma offset_eq (h : Geometry u x) : 2*log (scale u x) = offsetLog x u := by
  have ha : 0 < 1+x*u/2 := by linarith only [h.skew.1]
  have hb : 0 < 1-x*u/2 := by linarith only [h.skew.2]
  have hu := h.positive
  rw [scale,log_rpow (zero_lt_one.trans_le h.ratio.1),Clock.left,Clock.right,
    div_div_div_cancel_right₀ (pow_ne_zero _ hu.ne'),log_div ha.ne' hb.ne',offsetLog]
  ring

lemma derivative (x : ℝ) : HasDerivAt (offsetLog x) (x/2) 0 := by
  have hd := ((hasDerivAt_id' (0:ℝ)).const_mul x).div_const 2
  refine ((((hd.const_add 1).log (by norm_num)).sub
    ((hd.const_sub 1).log (by norm_num))).div_const 2).congr_deriv ?_
  norm_num

variable (hx : x ∈ Icc (0:ℝ) 1.8) (U : Ultrafilter Steps)
    (hu : (U : Filter Steps) ≤ toward)

include hx in
lemma tilt : Tendsto (fun v => (grid hx v).tilt (log (scale v x))) toward (𝓝 (x/2)) := by
  have hp := derivative x
  have he := (continuousAt_dslope_same.mpr hp.differentiableAt).tendsto.comp shrinking
  rw [dslope_same,hp.deriv] at he
  have ht := (ratio hx).mul he
  rw [one_mul] at ht
  refine ht.congr' (.of_forall fun v => ?_)
  have hs := sub_smul_dslope (offsetLog x) 0 (v:ℝ)
  rw [sub_zero,smul_eq_mul,show offsetLog x 0 = 0 by simp [offsetLog],sub_zero] at hs
  simp only [Function.comp_apply,div_mul_eq_mul_div,hs,Mesh.tilt,offset_eq (valid hx v)]
  rfl

def zoom : Zoom Steps := ⟨U,grid hx,(step_limit hx).mono_left hu⟩

def ray : Ray (zoom hx U hu) (x/2) where
  t v := log (scale v x)
  nonneg := offset hx
  limit := (tilt hx).mono_left hu

theorem limit_ray :
    Tendsto (fun v : Steps => measurement v x) U (𝓝 (2*(ray hx U hu).a)) := by
  have ht := ((ratio hx).mono_left hu).pow 2
  have he := (ht.mul (ray hx U hu).area_limit).const_mul 2
  rw [one_pow,one_mul] at he
  refine he.congr' (.of_forall fun v => ?_)
  change 2 * (((v:ℝ)/step v x)^2 *
    (step v x^2 * Axis.spread (side v x) (log (scale v x))/2)) = measurement v x
  have hp : 0 < step v x := (grid hx v).pos
  rw [measurement]
  field_simp

include hx in
/-- An exact integral for the limiting height, with no asymptotic
formula for the orthogonal polynomials as a hypothesis. -/
theorem integral_limit :
    ∃ a, ReferenceIntegral 0 (x/2) a ∧
      Tendsto (fun u => measurement u x) (𝓝[>] 0) (𝓝 (2*a)) := by
  let R := ray hx (Ultrafilter.of toward) (Ultrafilter.of_le toward)
  refine ⟨R.a,R.integral,?_⟩
  have hm : map (fun v : Steps => (v:ℝ)) toward = 𝓝[>] (0:ℝ) :=
    map_comap_of_mem step_range
  rw [← hm,tendsto_map'_iff,Filter.tendsto_iff_ultrafilter]
  intro V hv
  rw [R.integral.unique (ray hx V hv).integral]
  exact limit_ray hx V hv

/-- A fixed scaled tilt on the grids at zero gives a solution of the
normalized boundary value problem at every nonnegative offset. -/
theorem exists_unique {y : ℝ} (hy : 0 ≤ y) :
    ∃! a, ReferenceIntegral 0 y a := by
  let A := zoom (x:=0) (by norm_num) (Ultrafilter.of toward) (Ultrafilter.of_le toward)
  let R := Ray.fixed A hy
  exact ⟨R.a,R.integral,fun _ h => h.unique R.integral⟩

end Kpz.Profile.Schur.Rectangle
