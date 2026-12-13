import Kpz.Profile.ScatterLocalReal

/-!
# Analytic continuation for all local inputs

The crossed trace is separately holomorphic throughout each open
strip and continuous in both rapidities together. In particular any
vector supported on a finite interval has a holomorphic Gram kernel
for the real rectangular row family.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.LaxFamily
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

open Cut

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {u v : E → ℂ} {z : E}

lemma differentiable_aux (β : Type) [Fintype β] [DecidableEq β]
    {A : E → Matrix ι ι ℂ} (h : DifferentiableAt ℂ A z) :
    DifferentiableAt ℂ (fun x => auxHom ι β (A x)) z :=
  (auxHom ι β).toLinearMap.toContinuousLinearMap.differentiableAt.comp z h

namespace RectangleModule

variable {n d a s r : ℕ} [NeZero d] (R : RectangleModule ι d a s)
  (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S)
  (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)

include hs in
lemma differentiable_localKernel (A B : Matrix (Cfg d r) (Cfg d r) ℂ)
    (hu : DifferentiableAt ℂ u z) (hv : DifferentiableAt ℂ v z)
    (hu' : u z ∈ strip) (hv' : v z ∈ strip) :
    DifferentiableAt ℂ (fun x => R.localKernel ha₀ ha A B (u x) (v x)) z := by
  have ht : DifferentiableAt ℂ (fun x => exchangeParam (u x) (v x)) z :=
    (differentiableAt_const _).mul (hu.sub hv)
  have hp := exchange_in_strip hu' hv'
  have hm : |(-(exchangeParam (u z) (v z))).re| < 1 := by rwa [Complex.neg_re, abs_neg]
  have hw : DifferentiableAt ℂ (fun _ : E => (swapM : Matrix (ι × ι) (ι × ι) ℂ)) z :=
    differentiableAt_const _
  have h₁ := differentiable_aux (Cfg d r)
    (((R.differentiable_strip ha₀ ha hm).comp z ht.neg).mul hw)
  have h₂ := differentiable_aux (Cfg d r)
    (hw.mul ((R.differentiable_strip ha₀ ha hp).comp z ht))
  have h₃ := differentiable_inverseAction (differentiable_polynomialRow R.pairA hu r)
    (polynomialRow_unit (R.pairA_quadratic ha.le) (width_ge_one ha₀ hs) hu' r)
    (siteHom (ι × ι) _ Aᴴ)
  have h₄ := differentiable_inverseAction (differentiable_polynomialRow R.pairB hv r)
    (polynomialRow_unit (R.pairB_quadratic ha.le) (width_ge_one ha₀ hs) hv' r)
    (siteHom (ι × ι) _ B)
  exact differentiable_tau (((h₁.mul h₃).mul h₂).mul h₄)

def localStripKernel (hs : 1 ≤ s) (p : ℤ) (A B : Matrix (Cfg d r) (Cfg d r) ℂ) :
    StripKernel (fun u v => ⟪(R.realGate S hS ha.le ha₀ u).Trow (emb p r A),
      (R.realGate S hS ha.le ha₀ v).Trow (emb p r B)⟫_ℂ) where
  K := R.localKernel ha₀ ha A B
  real := R.localKernel_real S hS ha₀ ha hs p A B
  left _ hz _ hw := (R.differentiable_localKernel ha₀ ha hs A B
    differentiableAt_id (differentiableAt_const _) hw hz).differentiableWithinAt
  right _ hz _ hw := (R.differentiable_localKernel ha₀ ha hs A B
    (differentiableAt_const _) differentiableAt_id hz hw).differentiableWithinAt
  continuous _ hz := (R.differentiable_localKernel ha₀ ha hs A B
    differentiableAt_fst differentiableAt_snd hz.1 hz.2).continuousAt.continuousWithinAt

end RectangleModule

end Kpz.Profile.Scatter

namespace Kpz.Profile.Cut

variable {n d : ℕ} [NeZero d] (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S)

def localRectangularKernel (i : RowIndex d) (x : Hs d) (hx : x ∈ Loc d) :
    StripKernel (fun u v => ⟪rectangularRows S hS i u x, rectangularRows S hS i v x⟫_ℂ) := by
  have h : ∃ m : ℕ, x ∈ HL (Iv (-(m:ℤ)) (2*m+1)) := hx
  let A := toMat (-(h.choose:ℤ)) (2*h.choose+1) x
  have he : emb (-(h.choose:ℤ)) _ A = x := emb_eq_of_mem h.choose_spec
  rw [← he]
  exact (Scatter.exteriorRectangle (row_height i) (i.2+1)).localStripKernel S hS
    (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _) _ A A

end Kpz.Profile.Cut
