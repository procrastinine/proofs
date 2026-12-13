import Kpz.Profile.ScatterProductPair
import Kpz.Profile.ScatterLocalKernel

/-!
# Holomorphic continuation of the ordered product

The product kernel is obtained by evaluating a finite polynomial
row and its inverse on the support of two local vectors. Along the
conjugate diagonal it is a matrix element of the paired row.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.LaxFamily
open scoped InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

open Cut

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {n d a s r : ℕ} [NeZero d]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {u v : E → ℂ} {z : E}

lemma differentiable_intervalTest (A : Matrix (Cfg d r) (Cfg d r) ℂ)
    {X : E → Matrix (ι × Cfg d r) (ι × Cfg d r) ℂ} (h : DifferentiableAt ℂ X z) :
    DifferentiableAt ℂ (fun x => intervalTest A (X x)) z := by
  have ht : DifferentiableAt ℂ (fun x => trace (siteHom ι (Cfg d r) Aᴴ * X x)) z :=
    (Matrix.traceLinearMap (ι × Cfg d r) ℂ ℂ).toContinuousLinearMap.differentiableAt.comp z
      ((differentiableAt_const _).mul h)
  exact (differentiableAt_const _).mul ((differentiableAt_const _).mul ht)

namespace RectangleModule

variable (R : RectangleModule ι d a s)
  (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S)
  (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)

include ha₀ ha hs in
lemma differentiable_productKernel (A B : Matrix (Cfg d r) (Cfg d r) ℂ)
    (hu : DifferentiableAt ℂ u z) (hv : DifferentiableAt ℂ v z)
    (hu' : u z ∈ strip) (hv' : v z ∈ strip) :
    DifferentiableAt ℂ (fun x => R.productKernel A B (u x) (v x)) z := by
  have h : DifferentiableAt ℂ (fun x => R.doubleRow (u x) (v x) r) z :=
    (differentiable_polynomialRow R.pairA hu r).mul (differentiable_polynomialRow R.pairB hv r)
  exact differentiable_intervalTest A (differentiable_inverseAction h
    (R.doubleRow_unit ha₀ ha hs hu' hv' r) (siteHom (ι × ι) _ B))

def productStripKernel (hs : 1 ≤ s) (p : ℤ) (A B : Matrix (Cfg d r) (Cfg d r) ℂ) :
    StripKernel (fun u v => ⟪emb p r A, (R.realGate S hS ha.le ha₀ v).Trow
      ((R.realGate S hS ha.le ha₀ u).Trow (emb p r B))⟫_ℂ) where
  K := R.productKernel A B
  real := R.productKernel_real S hS ha₀ ha hs p A B
  left _ hz _ hw := (R.differentiable_productKernel ha₀ ha hs A B
    differentiableAt_id (differentiableAt_const _) hw hz).differentiableWithinAt
  right _ hz _ hw := (R.differentiable_productKernel ha₀ ha hs A B
    (differentiableAt_const _) differentiableAt_id hz hw).differentiableWithinAt
  continuous _ hz := (R.differentiable_productKernel ha₀ ha hs A B
    differentiableAt_fst differentiableAt_snd hz.1 hz.2).continuousAt.continuousWithinAt

end RectangleModule

end Kpz.Profile.Scatter

namespace Kpz.Profile.Cut

open Scatter

variable {n d : ℕ} [NeZero d] (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S)

def pairedRows (i : RowIndex d) (u t : ℝ) (ht : |t| ≤ 1) : Hs d →L[ℂ] Hs d :=
  ((exteriorRectangle (row_height i) (i.2+1)).pairedAsGate
    (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _) u t ht).Trow

lemma common_local_interval {x y : Hs d} (hx : x ∈ Loc d) (hy : y ∈ Loc d) :
    ∃ m : ℕ, x ∈ HL (Iv (-(m:ℤ)) (2*m+1)) ∧ y ∈ HL (Iv (-(m:ℤ)) (2*m+1)) := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨q,hq⟩ := hy
  have h₁ := le_max_left p q
  have h₂ := le_max_right p q
  refine ⟨max p q, HL_mono (Iv_subset ?_ ?_) hp, HL_mono (Iv_subset ?_ ?_) hq⟩ <;>
    push_cast <;> omega

private theorem pairedKernel_exists (i : RowIndex d) (x y : Hs d) (hx : x ∈ Loc d)
    (hy : y ∈ Loc d) :
    ∃ K : StripKernel (fun u v => ⟪x, rectangularRows S hS i v (rectangularRows S hS i u y)⟫_ℂ),
    ∀ (u t : ℝ) (ht : |t| < 1), K.K (upperPoint u t) (conj (upperPoint u t)) =
      ⟪x, pairedRows i u t ht.le y⟫_ℂ := by
  obtain ⟨m, hm, hm'⟩ := common_local_interval hx hy
  let R := exteriorRectangle (row_height i) (i.2+1)
  rw [← emb_eq_of_mem hm, ← emb_eq_of_mem hm']
  exact ⟨R.productStripKernel S hS (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _) _ _ _,
    R.productKernel_pair (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _) _ _ _⟩

def pairedRectangularKernel (i : RowIndex d) (x y : Hs d) (hx : x ∈ Loc d) (hy : y ∈ Loc d) :
    StripKernel (fun u v => ⟪x, rectangularRows S hS i v (rectangularRows S hS i u y)⟫_ℂ) :=
  (pairedKernel_exists S hS i x y hx hy).choose

theorem pairedRectangularKernel_pair (i : RowIndex d) (x y : Hs d)
    (hx : x ∈ Loc d) (hy : y ∈ Loc d) (u t : ℝ) (ht : |t| < 1) :
    (pairedRectangularKernel S hS i x y hx hy).K (upperPoint u t) (conj (upperPoint u t)) =
      ⟪x, pairedRows i u t ht.le y⟫_ℂ :=
  (pairedKernel_exists S hS i x y hx hy).choose_spec u t ht

end Kpz.Profile.Cut
