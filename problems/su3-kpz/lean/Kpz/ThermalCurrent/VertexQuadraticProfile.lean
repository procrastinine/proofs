import Kpz.ThermalCells.QuadraticBraid
import Kpz.ThermalCells.JetBounds

/-!
# A compact scalar family for the quadratic gate

Write the spectral variable as `u-z`, with `u ≥ s ≥ 1`. The gate minus
the identity has an overall factor `s/u`. Its remaining coefficients
are smooth functions of `z/u` near zero on the compact square of
parameters `1/s` and `s/u`. Every positive derivative thus contributes
a further factor of at least `1/u`.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped ContDiff

namespace Kpz.ThermalCurrent.Quadratic.Scaling

abbrev Params := ℝ × ℝ

private lemma partial_smooth {f : Params → ℝ → ℝ} {p : Params} {z : ℝ}
    (h : ContDiffAt ℝ ∞ (Function.uncurry f) (p,z)) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun x : Params × ℝ => iteratedDeriv n (f x.1) x.2) (p,z) := by
  induction n with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact h
  | succ n ih =>
    let F := fun (x : Params × ℝ) t => iteratedDeriv n (f x.1) t
    have hi : ContDiffAt ℝ ∞ (Function.uncurry F) ((p,z),z) :=
      ContDiffAt.comp ((p,z),z) (𝕜:=ℝ) (n:=∞) (f:=fun x : (Params × ℝ) × ℝ => (x.1.1,x.2))
        (g:=fun x : Params × ℝ => iteratedDeriv n (f x.1) x.2) ih (by fun_prop)
    have hd : ContDiffAt ℝ ∞ (fun x : Params × ℝ => fderiv ℝ (F x) x.2) (p,z) :=
      hi.fderiv (g:=Prod.snd) contDiffAt_snd (by simp)
    simp only [iteratedDeriv_succ]
    exact hd.clm_apply (contDiffAt_const (c:=(1:ℝ)))

def square : Set Params := Set.Icc 0 1 ×ˢ Set.Icc 0 1

lemma uniform_derivatives {f : Params → ℝ → ℝ}
    (hf : ∀ p ∈ square, ContDiffAt ℝ ∞ (Function.uncurry f) (p,0)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ square, ∀ n ≤ m, ‖iteratedDeriv n (f p) 0‖ ≤ C := by
  have hu (n : ℕ) : ∃ C : ℝ, ∀ p ∈ square, ‖iteratedDeriv n (f p) 0‖ ≤ C := by
    have hs : IsCompact square := isCompact_Icc.prod isCompact_Icc
    refine hs.exists_bound_of_continuousOn (f:=fun p => iteratedDeriv n (f p) 0) ?_
    intro p hp
    exact (((partial_smooth (hf p hp) n).continuousAt).comp
      (f:=fun x => (x,(0:ℝ))) (by fun_prop)).continuousWithinAt
  choose C hc using hu
  refine ⟨∑ j ∈ range (m+1), |C j|,sum_nonneg fun _ _ => abs_nonneg _,fun p hp n hn => ?_⟩
  exact ((hc n p hp).trans (le_abs_self _)).trans
    (single_le_sum (f:=fun j => |C j|) (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega)))

def main (h x : ℝ) := ((1+h*x/2)^2 + (h*x/6)^2)/2

def tail (h x : ℝ) := ((1+h*x/2)^2 - (h*x/6)^2)^2/16

def radical (h : ℝ) (p : Params) (z : ℝ) :=
  (1-z)^4 + p.2^2 * main h p.1 * (1-z)^2 + p.2^4 * tail h p.1

def root (h : ℝ) (p : Params) (z : ℝ) := Real.sqrt (radical h p z)

/-- The rationalized coefficient avoids division by a vanishing parameter. -/
def scalar (h : ℝ) (p : Params) (z : ℝ) :=
  -p.2 * (main h p.1 * (1-z)^2 + p.2^2 * tail h p.1) /
    (root h p z * (root h p z + (1-z)^2))

def linear (h : ℝ) (p : Params) (z : ℝ) := (1-z) / root h p z

def constant (h : ℝ) (p : Params) (z : ℝ) := p.2 / root h p z

lemma regular (h : ℝ) (p : Params) (z : ℝ) (hp : 0 < radical h p z) :
    ContDiffAt ℝ ∞ (Function.uncurry (scalar h)) (p,z) ∧
    ContDiffAt ℝ ∞ (Function.uncurry (linear h)) (p,z) ∧
    ContDiffAt ℝ ∞ (Function.uncurry (constant h)) (p,z) := by
  have hr : 0 < root h p z := Real.sqrt_pos.2 hp
  have hd : ContDiffAt ℝ ∞ (Function.uncurry (root h)) (p,z) := by
    change ContDiffAt ℝ ∞ (fun x : Params × ℝ => Real.sqrt (radical h x.1 x.2)) _
    refine ContDiffAt.sqrt ?_ hp.ne'
    unfold radical main tail
    fun_prop
  change ContDiffAt ℝ ∞ (fun x : Params × ℝ => scalar h x.1 x.2) _ ∧
    ContDiffAt ℝ ∞ (fun x : Params × ℝ => linear h x.1 x.2) _ ∧
    ContDiffAt ℝ ∞ (fun x : Params × ℝ => constant h x.1 x.2) _
  refine ⟨?_,?_,?_⟩
  · unfold scalar
    refine ContDiffAt.div ?_ (hd.mul (hd.add (by fun_prop))) ?_
    · unfold main tail
      fun_prop
    · exact (mul_pos hr (add_pos_of_pos_of_nonneg hr (sq_nonneg _))).ne'
  · unfold linear
    exact ContDiffAt.div (by fun_prop) hd hr.ne'
  · unfold constant
    exact ContDiffAt.div (by fun_prop) hd hr.ne'

lemma at_zero (h : ℝ) (p : Params) : 0 < radical h p 0 := by
  unfold radical main tail
  rw [sub_zero]
  positivity

end Kpz.ThermalCurrent.Quadratic.Scaling
