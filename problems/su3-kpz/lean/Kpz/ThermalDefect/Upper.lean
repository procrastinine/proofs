import Kpz.ThermalDefect.ExchangePair

/-!
# Exchange on a closed half-strip

The exchange matrix sees twice the displacement. Its gap factors
are regular on the entire upper half-plane, even when they vanish.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}

open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows}

variable {F : ℝ → Term ι d} {H : ℝ → Term κ d}

open Kpz.Profile.Cut.Jet

variable {U : ℂ → Term ι d} {D : ℂ → Term κ d} {w : ℂ}

open Kpz.ThermalState.Fusion
variable {I J : Type*} [Fintype I] [Fintype J] {A : LaxFamily.Rep G ι}
    {P : PairSpectrum A V J} {C : Coordinates J I}


namespace Channel

variable {J' I' : Type*} [Fintype J'] [Fintype I']
    {S : PairSpectrum A A J'} {C' : Coordinates J' I'}


lemma upper_factor (hw : 0 ≤ w.im) {k : ℤ} (hk : 2 ≤ k) :
    AnalyticAt ℂ (rationalPhase (-(k:ℝ))) w := by
  rw [phase_negative]
  have h₁ : AnalyticAt ℂ (fun z => z-tip*k) w := analyticAt_id.sub analyticAt_const
  have h₂ : AnalyticAt ℂ (fun z => z+tip*k) w := analyticAt_id.add analyticAt_const
  refine h₁.div h₂ ?_
  intro h
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have h' := congrArg Complex.im h
  simp [tip] at h'
  linarith

omit [Fintype J] in
lemma upper_label (hp : Phases C) (hw : 0 ≤ w.im) (j : J) :
    AnalyticAt ℂ (fun z => rawComplex C z j) w := by
  unfold rawComplex
  refine Finset.analyticAt_fun_prod _ fun i _ => Finset.analyticAt_fun_prod _ fun n hn => ?_
  obtain ⟨k,hk,he⟩ := hp j i n (mem_range.mp hn)
  rw [he]
  exact upper_factor hw hk

lemma upper_gate (S : PairSpectrum A A J') (hc : Phases C') (hw : 0 ≤ w.im) :
    AnalyticAt ℂ (spectralGate S C') w := by
  unfold spectralGate PairSpectrum.op
  apply Finset.analyticAt_fun_sum
  exact fun j _ => (upper_label hc hw j).smul analyticAt_const

lemma embed {f : ℂ → Mat ι} (L : Mat ι →ₐ[ℂ] Mat κ) (hf : AnalyticAt ℂ f w) :
    AnalyticAt ℂ (fun z => L (f z)) w :=
  (L.toLinearMap.toContinuousLinearMap.analyticAt _).comp hf

omit [NeZero d] in
lemma ordered_analytic (hu : Holomorphic U) {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f w) (hg : AnalyticAt ℂ g w)
    (hx : Strip.inside (f w)) (hy : Strip.inside (g w)) :
    AnalyticAt ℂ (fun z => ordered U U (f z) (g z)) w :=
  (embed (gA ι) ((hu.analytic _ hx).comp hf)).mul
    (embed (gB ι) ((hu.analytic _ hy).comp hg))

omit [NeZero d] in
lemma exchange_analytic (S : PairSpectrum A A J') (hc : Phases C') (hw : 0 ≤ w.im) :
    AnalyticAt ℂ (fun z => auxHom _ (Fin d) (swapM * spectralGate S C' (2*z))) w := by
  have hw' : 0 ≤ (2*w).im := by simp; linarith
  have h : AnalyticAt ℂ (fun z => 2*z) w := analyticAt_const.mul analyticAt_id
  exact embed (auxHom _ _) (analyticAt_const.mul ((upper_gate S hc hw').comp h))


lemma side (u : ℝ) (h : w.im ∈ Set.Icc 0 (1/2)) :
    Strip.inside ((u:ℂ) + w) ∧ Strip.inside ((u:ℂ) - w) := by
  simp [Strip.inside,abs_of_nonneg h.1]
  simpa only [one_div] using h.2

theorem complex_braid [Nonempty ι] (h : C.Matches P) (hp : Phases C)
    (hs : C'.Matches S) (hc : Phases C') (u : ℝ) (hw : w.im ∈ Set.Icc 0 (1/2)) :
    Wire (swapM * spectralGate S C' (2*w))
      (ordered (spectralGate P C) (spectralGate P C) (u-w) (u+w))
      (ordered (spectralGate P C) (spectralGate P C) (u+w) (u-w)) := by
  let V := spectralGate P C
  let T := fun z => auxHom _ (Fin d) (swapM * spectralGate S C' (2*z))
  let F := fun z => ordered V V (u-z) (u+z) * T z
  let H := fun z => T z * ordered V V (u+z) (u-z)
  let K := Complex.imLm ⁻¹' Set.Icc (0:ℝ) (1/2)
  have h0 : ((0:ℝ):ℂ) ∈ K := by simp [K]
  have hk : IsPreconnected K :=
    ((convex_Icc (𝕜:=ℝ) (0:ℝ) (1/2)).linear_preimage Complex.imLm).isPreconnected
  have ha (z : ℂ) (hz : z ∈ K) : AnalyticAt ℂ F z ∧ AnalyticAt ℂ H z := by
    have h₁ : AnalyticAt ℂ (fun x => (u:ℂ)+x) z := analyticAt_const.add analyticAt_id
    have h₂ : AnalyticAt ℂ (fun x => (u:ℂ)-x) z := analyticAt_const.sub analyticAt_id
    obtain ⟨hp',hm'⟩ := side u (w:=z) hz
    have ht : AnalyticAt ℂ T z := exchange_analytic S hc hz.1
    have hv : Holomorphic V := holomorphic hp P
    exact ⟨(ordered_analytic hv h₂ h₁ hm' hp').mul ht,
      ht.mul (ordered_analytic hv h₁ h₂ hp' hm')⟩
  change F w = H w
  refine along_connected hk h0 (fun z hz => (ha z hz).1) (fun z hz => (ha z hz).2) ?_ hw
  intro x
  have e := braid h hp hs hc (u+x) (u-x)
  rw [Complex.ofReal_add,Complex.ofReal_sub,show (u:ℂ)+x-(u-x) = 2*x by ring] at e
  exact e

end Channel
end Kpz.ThermalDefect
