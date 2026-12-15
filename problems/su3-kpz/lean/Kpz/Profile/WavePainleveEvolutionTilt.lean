module

public import Kpz.Profile.WavePainleveEvolutionForms

/-!
# Tilt derivatives through zero

Reflection makes the primitive and the product even in the tilt, and
the weighted difference of squares odd. Their derivative formulas on
the two half-lines have common continuous limits at zero.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace Kpz.Profile.Painleve.Evolution

private lemma reflected_derivative {f g d e : ℝ → ℝ} (c : ℝ)
    (hf : Continuous f) (hd : Continuous d) (hg : ∀ y, 0 < y → HasDerivAt g (e y) y)
    (hp : ∀ y, 0 < y → f y = g y ∧ d y = e y)
    (hn : ∀ y, y < 0 → f y = c*g (-y) ∧ d y = -c*e (-y)) (y : ℝ) :
    HasDerivAt f (d y) y := by
  have h (x : ℝ) (hx : x ≠ 0) : HasDerivAt f (d x) x := by
    rcases lt_or_gt_of_ne hx with h|h
    · rw [(hn _ h).2]
      have he := ((hg (-x) (neg_pos.mpr h)).comp x (hasDerivAt_id' x).neg).const_mul c
      refine (he.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [gt_mem_nhds h] with z hz using (hn z hz).1
      ring
    rw [(hp _ h).2]
    refine (hg x h).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with z hz using (hp z hz).1
  by_cases hy : y = 0
  · subst y
    exact removable hf hd h
  exact h y hy

variable (T : Tilt) (y s : ℝ)

lemma D_tilt_continuous : Continuous (fun y => D T y s) :=
  (D_joint T).comp (continuous_id.prodMk (continuous_const (y:=s)))

lemma P_tilt_continuous : Continuous (fun y => T.P |y| s) :=
  (P_joint T).comp (continuous_id.prodMk (continuous_const (y:=s)))

lemma p_tilt_continuous : Continuous (fun y => T.p |y| s) :=
  (p_joint T).comp (continuous_id.prodMk (continuous_const (y:=s)))

lemma tilt_P :
    HasDerivAt (fun z => T.P |z| s) (T.v s*D T y s - y*T.p |y| s) y := by
  refine reflected_derivative (g:=fun z => T.P z s)
    (e:=fun z => T.v s*(T.X z s^2 - T.Y z s^2) - z*T.p z s)
    (d:=fun z => T.v s*D T z s - z*T.p |z| s) 1 (P_tilt_continuous T s)
    ((continuous_const.mul (D_tilt_continuous T s)).sub
      (continuous_id.mul (p_tilt_continuous T s))) (fun _ h => T.dP h s) ?_ ?_ y
  · intro z hz
    simp only [abs_of_pos hz,D_nonneg_tilt T hz.le,and_self]
  intro z hz
  rw [abs_of_neg hz,D_neg_tilt T hz]
  constructor <;> ring

lemma tilt_G : HasDerivAt (fun z => T.G |z| s)
    (R T y s - 2*y*T.P |y| s) y := by
  have hg : Continuous (fun z => T.G |z| s) := by
    simp only [Tilt.G,Tilt.P,Tilt.R]
    have hx := (T.continuous_X s).comp_continuous continuous_abs abs_nonneg
    have hy := (T.continuous_Y s).comp_continuous continuous_abs abs_nonneg
    simp only [Function.comp_def] at hx hy
    fun_prop
  refine reflected_derivative (g:=fun z => T.G z s) (e:=fun z => T.J z s)
    (d:=fun z => R T z s - 2*z*T.P |z| s) 1 hg
    ((continuous_const.mul (D_tilt_continuous T s)).sub
      ((continuous_const.mul continuous_id).mul (P_tilt_continuous T s)))
    (fun _ h => T.dG h s) ?_ ?_ y
  · intro z hz
    rw [abs_of_pos hz,R_nonneg_tilt T hz.le]
    exact ⟨rfl,rfl⟩
  intro z hz
  rw [abs_of_neg hz,R_neg_tilt T hz,Tilt.J]
  constructor <;> ring

lemma tilt_R : HasDerivAt (fun z => R T z s)
    ((s-y^2+2*T.q s^2)*T.p |y| s-4*T.q s*T.v s*T.P |y| s) y := by
  refine reflected_derivative (f:=fun z => R T z s) (g:=fun z => T.R z s)
    (e:=fun z => (s-z^2+2*T.q s^2)*T.p z s - 4*T.q s*T.v s*T.P z s)
    (d:=fun z => (s-z^2+2*T.q s^2)*T.p |z| s-4*T.q s*T.v s*T.P |z| s)
    (-1) (continuous_const.mul (D_tilt_continuous T s)) ?_ (fun _ h => T.dR h s) ?_ ?_ y
  · have hp := P_tilt_continuous T s
    have hq := p_tilt_continuous T s
    fun_prop
  · intro z hz
    rw [abs_of_pos hz,R_nonneg_tilt T hz.le]
    exact ⟨rfl,rfl⟩
  intro z hz
  rw [abs_of_neg hz,R_neg_tilt T hz]
  constructor <;> ring

lemma edge_R : HasDerivAt (R T y)
    (T.v s*D T y s+y*T.p |y| s) s := by
  rcases le_or_gt 0 y with h|h
  · rw [abs_of_nonneg h,D_nonneg_tilt T h,show R T y = T.R y from
      funext (R_nonneg_tilt T h)]
    exact T.edgeR h s
  rw [abs_of_neg h,D_neg_tilt T h,show R T y = fun x => -T.R (-y) x from
    funext (R_neg_tilt T h)]
  exact (T.edgeR (neg_nonneg.mpr h.le) s).neg.congr_deriv (by ring)

end Kpz.Profile.Painleve.Evolution
