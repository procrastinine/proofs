import Kpz.Profile.ScatterTransportKernel
import Kpz.Profile.ScatterFusionSimilarity
import Kpz.Profile.WaveStripKernel

/-!
# Holomorphic kernel for every transported rectangular charge

The finite pairing is jointly differentiable on the product of the
two open strips. At real rapidities it equals the Hilbert space inner
product of the original rows applied to the normalized local charge.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.LaxFamily
open scoped InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

open Cut

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {u v : E → ℂ} {z : E}

lemma exchange_in_strip {u v : ℂ} (hu : u ∈ strip) (hv : v ∈ strip) :
    |(exchangeParam u v).re| < 1 := by
  change |u.im| < 1/2 at hu
  change |v.im| < 1/2 at hv
  rw [exchangeParam_re]
  linarith [abs_sub u.im v.im]

lemma quadratic_nonzero {u : ℂ} {r : ℝ} (hu : u ∈ strip) (hr : 1 ≤ r) :
    u^2 + (r : ℂ)^2 ≠ 0 := by
  change |u.im| < 1/2 at hu
  intro he
  have h := congrArg Complex.re he
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re] at h
  nlinarith [sq_abs u.im, abs_nonneg u.im, sq_nonneg u.re]

lemma differentiable_tau {A : E → Matrix ι ι ℂ} (h : DifferentiableAt ℂ A z) :
    DifferentiableAt ℂ (fun x => tauA (A x)) z := by
  have ht : DifferentiableAt ℂ (fun x => trace (A x)) z :=
    (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap.differentiableAt.comp z h
  exact (differentiableAt_const _).mul ht

namespace RectangleModule

variable {n d a s : ℕ} [NeZero d] (R : RectangleModule ι d a s)
  (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S)
  (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
  (q : Matrix (Fin d) (Fin d) ℂ)

include hs ha₀ in
lemma differentiable_siteLoss (hu : DifferentiableAt ℂ u z) (hz : u z ∈ strip) :
    DifferentiableAt ℂ (fun x => siteLoss S a s (u x)) z := by
  let B : E → ℂ := fun x => (u x)^2 + (halfWidth a s : ℂ)^2
  have hB : DifferentiableAt ℂ B z := (hu.pow 2).add (differentiableAt_const _)
  have hn : B z ≠ 0 := quadratic_nonzero hz (width_ge_one ha₀ hs)
  simp only [siteLoss, div_eq_mul_inv]
  apply (differentiableAt_const _).mul
  simpa only [B, Pi.inv_def, div_eq_mul_inv] using hB.inv hn

lemma differentiable_pair (hu : DifferentiableAt ℂ u z) (hv : DifferentiableAt ℂ v z)
    (hu' : u z ∈ strip) (hv' : v z ∈ strip) :
    DifferentiableAt ℂ (fun x => R.holomorphicPair ha₀ ha q (u x) (v x)) z := by
  have ht : DifferentiableAt ℂ (fun x => exchangeParam (u x) (v x)) z :=
    (differentiableAt_const _).mul (hu.sub hv)
  have hp := exchange_in_strip hu' hv'
  have hm : |(-(exchangeParam (u z) (v z))).re| < 1 := by rwa [Complex.neg_re, abs_neg]
  let Q := siteHom ι ι (R.action q)
  have hQ : DifferentiableAt ℂ (fun _ : E => Q) z := differentiableAt_const _
  have h₁ := (R.differentiable_strip ha₀ ha hm).comp z ht.neg
  have h₂ := (R.differentiable_strip ha₀ ha hp).comp z ht
  exact differentiable_tau (((h₁.mul hQ).mul h₂).mul hQ)

include hs in
lemma differentiable_rawKernel (hu : DifferentiableAt ℂ u z) (hv : DifferentiableAt ℂ v z)
    (hu' : u z ∈ strip) (hv' : v z ∈ strip) :
    DifferentiableAt ℂ (fun x => R.rawKernel S ha₀ ha q (u x) (v x)) z := by
  have h₁ := differentiable_siteLoss S ha₀ hs hu hu'
  have h₂ := differentiable_siteLoss S ha₀ hs hv hv'
  have h₃ := R.differentiable_pair ha₀ ha q hu hv hu' hv'
  exact (((differentiableAt_const _).sub (h₁.mul (differentiableAt_const _))).sub
    (h₂.mul (differentiableAt_const _))).add ((h₁.add h₂).mul h₃)

include hs in
lemma differentiable_chargeKernel (hu : DifferentiableAt ℂ u z) (hv : DifferentiableAt ℂ v z)
    (hu' : u z ∈ strip) (hv' : v z ∈ strip) :
    DifferentiableAt ℂ (fun x => R.chargeKernel S ha₀ ha q (u x) (v x)) z :=
  (differentiableAt_const _).mul ((differentiableAt_const _).mul
    (R.differentiable_rawKernel S ha₀ ha hs q hu hv hu' hv'))

def stripKernel (hs : 1 ≤ s) (hh : q.IsHermitian) (ht : trace q = 0) :
    StripKernel (fun u v => ⟪(R.realGate S hS ha.le ha₀ u).Trow (ev q),
      (R.realGate S hS ha.le ha₀ v).Trow (ev q)⟫_ℂ) where
  K := R.chargeKernel S ha₀ ha q
  real := R.chargeKernel_real S hS ha₀ ha hh ht
  left _ hz _ hw := (R.differentiable_chargeKernel S ha₀ ha hs q
    differentiableAt_id (differentiableAt_const _) hw hz).differentiableWithinAt
  right _ hz _ hw := (R.differentiable_chargeKernel S ha₀ ha hs q
    (differentiableAt_const _) differentiableAt_id hz hw).differentiableWithinAt
  continuous _ hz := (R.differentiable_chargeKernel S ha₀ ha hs q
    differentiableAt_fst differentiableAt_snd hz.1 hz.2).continuousAt.continuousWithinAt

end RectangleModule

end Kpz.Profile.Scatter

namespace Kpz.Profile.Cut

variable {n d : ℕ} [NeZero d] (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S)

lemma row_height_lt (i : RowIndex d) : i.1.val + 1 < d := by
  have := i.1.isLt
  omega

def rectangularKernel (i : RowIndex d) {q : Matrix (Fin d) (Fin d) ℂ}
    (hh : q.IsHermitian) (ht : trace q = 0) :
    StripKernel (fun u v => ⟪rectangularRows S hS i u (ev q),
      rectangularRows S hS i v (ev q)⟫_ℂ) :=
  (Scatter.exteriorRectangle (row_height i) (i.2+1)).stripKernel S hS
    (Nat.succ_pos _) (row_height_lt i) q (Nat.succ_pos _) hh ht

end Kpz.Profile.Cut
