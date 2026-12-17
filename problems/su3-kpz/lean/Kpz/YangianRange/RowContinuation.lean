import Kpz.YangianRange.LocalVariation

/-!
# Continuing the weak row identity

The end insertions need only exist at large real rapidities. The
scalar observable obtained by testing against interior matrices is
analytic on the whole axis, since only the unperturbed gates occur.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.Setting Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Row
open Periodic Cells

variable {N d n L m k : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d]

private lemma poly_axis (p : Polynomial ℂ) (z : ℝ) :
    AnalyticAt ℝ (fun u : ℝ => p.eval (u:ℂ)) z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact hp.fun_add hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact analyticAt_const.fun_mul ((Complex.ofRealCLM.analyticAt z).pow n)

private lemma label_axis {r : ℝ → ℂ} (hr : RealAxisRational r) (z : ℝ) :
    AnalyticAt ℝ r z := by
  obtain ⟨P,Q,hQ,hr⟩ := hr
  rw [funext hr]
  exact (poly_axis P z).div (poly_axis Q z) (hQ z)

lemma analytic_physical (Q : RationalSquare V) (z : ℝ) :
    AnalyticAt ℝ Q.R z := by
  unfold RationalSquare.R PairSpectrum.op
  exact Finset.analyticAt_fun_sum (f := fun j u => Q.z u j • Q.S.pair.P j)
    univ fun j _ => (label_axis (Q.labels.rational j) z).fun_smul analyticAt_const

lemma analytic_walk (Q : RationalSquare V) [NeZero L] (i : Fin L) (n : ℕ) (z : ℝ) :
    AnalyticAt ℝ (walk Q i n) z := by
  induction n with
  | zero => rw [walk_zero]; exact analyticAt_const
  | succ n ih =>
    rw [walk_last]
    refine AnalyticAt.fun_mul ?_ ih
    let f := ((thA (d := d) (α := Fin d) (i+(n:Fin L))).toLinearMap.restrictScalars
      ℝ).toContinuousLinearMap
    exact (f.analyticAt _).comp (analytic_physical Q z)

section Test

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℝ → Mat ι}
    {F O B : Mat ι}

lemma Weak.continue_axis (h : ∀ᶠ t : ℝ in atTop, Weak (M t) F O B)
    (ha : ∀ t, AnalyticAt ℝ M t) (u : ℝ) : Weak (M u) F O B := by
  let f := fun t => test (M t) (M t)ᴴ F O B
  have hf : AnalyticOnNhd ℝ f Set.univ := by
    intro z _
    have hm := ha z
    have hw : AnalyticAt ℝ (fun t => (M t)ᴴ) z :=
      ((starL ℝ (A:=Mat ι)).toContinuousLinearMap.analyticAt _).comp hm
    let τ := (traceLinearMap ι ℝ ℂ).toContinuousLinearMap
    have hs (X : Mat ι) := (hw.fun_mul (analyticAt_const (v:=X))).fun_mul hm
    exact (τ.analyticAt _).comp (analyticAt_const.fun_mul
      (((analyticAt_const.fun_mul (hs O)).fun_sub ((hs O).fun_mul analyticAt_const)).fun_sub
        (hs (F*O-O*F))))
  obtain ⟨z,hz⟩ := eventually_atTop.1 h
  have he : f =ᶠ[𝓝 (z+1)] (fun _ => 0) := by
    filter_upwards [lt_mem_nhds (show z < z+1 by linarith)] with t ht
    exact hz t (le_of_lt ht)
  exact congrFun (hf.eq_of_eventuallyEq (fun _ _ => analyticAt_const) he) u

end Test
end Kpz.Yangian.Range.Row
