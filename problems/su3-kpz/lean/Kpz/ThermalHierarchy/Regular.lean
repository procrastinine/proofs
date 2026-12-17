module

public import Kpz.ThermalHierarchy.Chord
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Differentiation in finite sets of flows

No topology on the infinite hierarchy is required. Smoothness is tested
on finite-dimensional affine subspaces. This permits differentiation of
the boost identity along a finite flow and gives the symmetry of mixed
derivatives.
-/

@[expose] public section
noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace Kpz.ThermalHierarchy

def Regular (M : Flows → ℝ) : Prop :=
  ∀ {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U],
    ∀ (L : U →ₗ[ℝ] Flows) (x : Flows), ContDiff ℝ ∞ (fun z => M (x + L z))

def hess (M : Flows → ℝ) (x d b : Flows) :=
  deriv (fun t : ℝ => direction M (x + t • d) b) 0

def plane (a b : Flows) : (ℝ × ℝ) →ₗ[ℝ] Flows where
  toFun z := z.1 • a + z.2 • b
  map_add' u v := by simp [add_smul,add_add_add_comm]
  map_smul' t u := by simp [smul_add,smul_smul]

lemma plane_apply (a b : Flows) (s t : ℝ) : plane a b (s,t) = s • a + t • b := rfl

namespace Regular

variable {M : Flows → ℝ} (R : Regular M)

section

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (L : U →ₗ[ℝ] Flows) (x : Flows)

include R

lemma pullback (z w : U) :
    direction M (x + L z) (L w) = fderiv ℝ (fun v => M (x + L v)) z w := by
  have h : HasDerivAt (fun t : ℝ => z + t • w) w 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add z)
  have hF := (R L x).differentiable (by simp)
  have he := ((hF (z + (0:ℝ) • w)).hasFDerivAt.comp_hasDerivAt 0 h).deriv
  simpa only [direction,Function.comp_def,map_add,map_smul,zero_smul,add_zero,add_assoc] using he

theorem curve {p : ℝ → U} {q : U} {t : ℝ} (h : HasDerivAt p q t) :
    HasDerivAt (fun s => M (x + L (p s))) (direction M (x + L (p t)) (L q)) t := by
  rw [R.pullback]
  exact (((R L x).differentiable (by simp) (p t)).hasFDerivAt.comp_hasDerivAt t h)

theorem mixed (a b : U) :
    HasDerivAt (fun t : ℝ => direction M (x + t • L a) (L b))
      (fderiv ℝ (fderiv ℝ (fun v => M (x + L v))) 0 a b) 0 := by
  let F := fun v => M (x + L v)
  have hs : ContDiff ℝ ∞ (fderiv ℝ F) := (R L x).fderiv_right (by simp)
  have hd := (hs.differentiable (by simp) 0).hasFDerivAt.clm_apply (hasFDerivAt_const b _)
  have h : HasDerivAt (fun s : ℝ => s • a) a 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const a
  have he : (fun t : ℝ => direction M (x + t • L a) (L b)) =
      (fun y => fderiv ℝ F y b) ∘ (fun t : ℝ => t • a) := by
    ext t
    rw [← map_smul,R.pullback]
    rfl
  rw [he]
  have hd' := hd
  rw [← zero_smul ℝ a] at hd'
  simpa using hd'.comp_hasDerivAt (0:ℝ) h

end

include R

theorem cross (x d b : Flows) :
    HasDerivAt (fun t : ℝ => direction M (x + t • d) b) (hess M x d b) 0 := by
  have h := R.mixed (plane d b) x (1,0) (0,1)
  simp only [plane_apply,zero_smul,one_smul,add_zero,zero_add] at h
  exact h.differentiableAt.hasDerivAt

theorem symm (x a b : Flows) : hess M x a b = hess M x b a := by
  have h₁ := (R.mixed (plane a b) x (1,0) (0,1)).deriv
  have h₂ := (R.mixed (plane a b) x (0,1) (1,0)).deriv
  simp only [plane_apply,zero_smul,one_smul,add_zero,zero_add] at h₁ h₂
  unfold hess
  rw [h₁,h₂]
  exact ((R (plane a b) x).contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

theorem line (x a : Flows) : ContDiff ℝ ∞ (fun t : ℝ => M (x + t • a)) := by
  simpa only [plane_apply,zero_smul,add_zero,id_eq] using
    ((R (plane a 0) x).comp₂ contDiff_id (contDiff_const (c := (0:ℝ))))

theorem add (x a b : Flows) : direction M x (a+b) = direction M x a + direction M x b := by
  have he (z : ℝ × ℝ) := R.pullback (plane a b) x 0 z
  have h := (map_add (fderiv ℝ (fun v => M (x + plane a b v)) 0) (1,0) (0,1))
  rw [← he,← he,← he] at h
  simpa [plane_apply,plane] using h

theorem scale (x a : Flows) (t : ℝ) : direction M x (t • a) = t * direction M x a :=
  direction_smul_of_diff _ _ _ ((R.line x a).differentiable (by simp))

theorem hess_add (x d a b : Flows) : hess M x d (a+b) = hess M x d a + hess M x d b := by
  have h := ((R.cross x d a).fun_add (R.cross x d b)).deriv
  simpa only [hess,R.add] using h

theorem hess_scale (x d a : Flows) (s : ℝ) : hess M x d (s • a) = s * hess M x d a := by
  simpa only [hess,R.scale] using ((R.cross x d a).const_mul s).deriv

theorem boost_deriv (hb : ∀ x, direction M x (shift x) = 0) (x d : Flows) :
    hess M x d (shift x) = -direction M x (shift d) := by
  have hf := (R.cross x d (shift x)).fun_add
    ((hasDerivAt_id' 0).fun_mul (R.cross x d (shift d)))
  have he : (fun t : ℝ => direction M (x + t • d) (shift x) +
      t * direction M (x + t • d) (shift d)) = fun _ => 0 := by
    ext t
    simpa only [map_add,map_smul,R.add,R.scale] using hb (x + t • d)
  rw [he] at hf
  have hz := hf.unique (hasDerivAt_const 0 (0:ℝ))
  simp only [zero_mul,zero_smul,one_mul,add_zero] at hz
  exact eq_neg_of_add_eq_zero_left hz

/-- All second variations are determined by M. The regularity hypothesis
can be obtained from analyticity in finite coordinates. -/
def form (x : Flows) : Flows →ₗ[ℝ] Flows →ₗ[ℝ] ℝ where
  toFun d :=
    { toFun := hess M x d
      map_add' := R.hess_add x d
      map_smul' := fun c a => R.hess_scale x d a c }
  map_add' u v := by
    apply LinearMap.ext
    intro b
    change hess M x (u+v) b = hess M x u b + hess M x v b
    rw [R.symm,R.hess_add,R.symm x b u,R.symm x b v]
  map_smul' c u := by
    apply LinearMap.ext
    intro b
    change hess M x (c • u) b = c * hess M x u b
    rw [R.symm,R.hess_scale,R.symm]

def trace (ha : ∀ x d : Flows, AnalyticOnNhd ℝ (fun t : ℝ => M (x + t • d)) univ)
    (hb : ∀ x, direction M x (shift x) = 0) : TraceData M where
  analytic := ha
  boost := hb
  H := R.form 0
  symm := R.symm 0
  variation d e := by
    change HasDerivAt _ (hess M 0 d e) _
    simpa only [zero_add] using R.cross 0 d e

end Regular

end Kpz.ThermalHierarchy
