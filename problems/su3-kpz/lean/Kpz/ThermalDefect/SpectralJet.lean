import Kpz.ThermalDefect.StackResponse

/-!
# Spectral derivatives on the closed strip

An entry may depend smoothly on the real displacement of a probe
and holomorphically on the rapidity. We only use finitely many real
derivatives at zero for any particular flow.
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


lemma shift_inside {w : ℂ} (hw : Strip.inside w) (t : ℝ) :
    Strip.inside (w - (t:ℂ)) := by simpa [Strip.inside] using hw

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E}

def displaced (f : ℂ → E) (w : ℂ) (t : ℝ) := f (w - (t:ℂ))

omit [CompleteSpace E] in
lemma shift_deriv {w : ℂ} {t : ℝ} (hf : AnalyticAt ℂ f (w-(t:ℂ))) :
    deriv (displaced f w) t = -deriv f (w-(t:ℂ)) := by
  have hh : HasDerivAt (fun u : ℝ => w-(u:ℂ)) (-1:ℂ) t :=
    (show HasDerivAt Complex.ofReal 1 t from Complex.ofRealCLM.hasDerivAt).const_sub _
  have he := (hf.differentiableAt.hasDerivAt.scomp t hh).deriv
  rw [neg_smul, one_smul] at he
  exact he

lemma shift_smooth (hf : ∀ w, Strip.inside w → AnalyticAt ℂ f w)
    {w : ℂ} (hw : Strip.inside w) : ContDiff ℝ ∞ (displaced f w) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have h : AnalyticAt ℝ (fun t : ℝ => w - (t:ℂ)) t :=
    analyticAt_const.sub (Complex.ofRealCLM.analyticAt _)
  exact (((hf _ (shift_inside hw t)).restrictScalars (𝕜:=ℝ)).comp (f:=fun r : ℝ => w - (r:ℂ)) h).contDiffAt

lemma displaced_jet {w : ℂ} (hf : AnalyticAt ℂ f w) (n : ℕ) :
    iteratedDeriv n (displaced f w) 0 = (-1:ℂ)^n • iteratedDeriv n f w := by
  induction n generalizing f with
  | zero => simp [displaced]
  | succ n ih =>
    have e : deriv (displaced f w) =ᶠ[𝓝 0] fun t => -displaced (deriv f) w t := by
      have h : Tendsto (fun t : ℝ => w - (t:ℂ)) (𝓝 0) (𝓝 w) := by
        simpa using (tendsto_const_nhds (x:=w)).sub (Complex.continuous_ofReal.tendsto 0)
      filter_upwards [h.eventually hf.eventually_analyticAt] with t ht
      exact shift_deriv ht
    rw [iteratedDeriv_succ']
    refine (e.iteratedDeriv_eq n).trans ?_
    rw [iteratedDeriv_fun_neg, ih hf.deriv, iteratedDeriv_succ', pow_succ', mul_smul,
      neg_smul, one_smul]

lemma derivatives_analytic {w : ℂ} (hf : AnalyticAt ℂ f w) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) w := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

end

theorem jet_map_local {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → A} (L : A →L[ℝ] E) {x : ℝ}
    (hf : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ ∞ f t) (n : ℕ) :
    iteratedDeriv n (fun t => L (f t)) x = L (iteratedDeriv n f x) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have he : deriv (fun t => L (f t)) =ᶠ[𝓝 x] fun t => L (deriv f t) := by
      filter_upwards [hf] with t ht
      exact (L.hasFDerivAt.comp_hasDerivAt t (ht.differentiableAt (by simp)).hasDerivAt).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    refine (he.iteratedDeriv_eq n).trans (ih ?_)
    filter_upwards [hf] with t ht
    have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) t := ht.fderiv_right (by simp)
    exact hd.clm_apply (contDiffAt_const (c:=(1:ℝ)))

structure SpectralJet (X : ℂ → ℝ → Mat ι) : Prop where
  smooth : ∀ w, Strip.inside w → Smooth (X w)
  local_smooth : ∀ w, Strip.inside w → ∀ᶠ v in 𝓝 w, ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ (X v) t
  analytic : ∀ w, Strip.inside w → ∀ n,
    AnalyticAt ℂ (fun v => iteratedDeriv n (X v) 0) w

namespace SpectralJet

variable {U W : ℂ → ℝ → Mat ι}

omit [DecidableEq ι] in
lemma fixed {f : ℝ → Mat ι} (hf : Smooth f) : SpectralJet (fun _ => f) :=
  ⟨fun _ _ => hf, fun _ _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => hf.contDiffAt, fun _ _ _ => analyticAt_const⟩

omit [DecidableEq ι] in
lemma of_shift {f : ℂ → Mat ι} (hf : ∀ w, Strip.inside w → AnalyticAt ℂ f w) :
    SpectralJet (displaced f) where
  smooth _ hw := shift_smooth hf hw
  local_smooth w hw := by
    filter_upwards [(hf w hw).eventually_analyticAt] with v hv
    have h : Tendsto (fun t : ℝ => v - (t:ℂ)) (𝓝 0) (𝓝 v) := by
      simpa using (tendsto_const_nhds (x:=v)).sub (Complex.continuous_ofReal.tendsto 0)
    filter_upwards [h.eventually hv.eventually_analyticAt] with t ht
    have h' : AnalyticAt ℝ (fun u : ℝ => v - (u:ℂ)) t :=
      analyticAt_const.sub (Complex.ofRealCLM.analyticAt _)
    exact ((ht.restrictScalars (𝕜:=ℝ)).comp (f:=fun r : ℝ => v - (r:ℂ)) h').contDiffAt
  analytic w hw n := by
    apply (analyticAt_const (v:=(-1:ℂ)^n) |>.smul (derivatives_analytic (hf w hw) n)).congr
    filter_upwards [(hf w hw).eventually_analyticAt] with v hv
    exact (displaced_jet hv n).symm

end SpectralJet
end Kpz.ThermalDefect
