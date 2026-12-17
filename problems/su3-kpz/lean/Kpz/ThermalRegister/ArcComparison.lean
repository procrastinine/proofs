import Kpz.ThermalRegister.ArcControl
import Kpz.ThermalRegister.ArcLift
import Kpz.ThermalRegister.ArcFrame

/-!
# Comparison of a sparse sweep with a single rotation

On an adjoint multiplet supported on m selected sites, a product of
quadratic gates acts to accuracy O((1+m)²/s) by amplifying its
one-site conjugation. The estimate holds before taking the register
trace and does not depend on the dimension of the auxiliary space.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent.Quadratic

open Sparse

variable {α τ : Type} [Fintype α] [DecidableEq α] [Fintype τ] [DecidableEq τ]
    {N d s n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}
    (P : Quadratic V α s h)
open Kpz.ThermalState Kpz.ThermalTransport Turn

def rotationCost (V : Rep G (Fin d)) (h : ℝ) :=
  liftCost V * Turn.cost V * velocityCost V h * (4 + 3 * Turn.cost V)

lemma velocityCost_nonneg (hv : 0 < V.cT) (hh : 0 < h) : 0 ≤ velocityCost V h := by
  have ha := size_pos hh
  have hb := rate_nonneg V h
  have hc := letterCost_nonneg hv hh
  have hd := reductionCost_nonneg hv hh
  unfold velocityCost bracketCost cubeCost cubeError
  positivity

lemma rotationCost_nonneg (hv : 0 < V.cT) (hh : 0 < h) : 0 ≤ rotationCost V h :=
  mul_nonneg (mul_nonneg (mul_nonneg (liftCost_nonneg V) (Turn.cost_nonneg V))
    (velocityCost_nonneg hv hh)) (by have := Turn.cost_nonneg V; positivity)

lemma arc_lift (hs : 1 ≤ s) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun z => thA i (P.arc z))
      (thA i (P.arc t) * thA i (P.velocity t)) t := by
  rw [← map_mul]
  let L := (thA (α:=α) (d:=d) i).toLinearMap
  have h₁ := (L.restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t (P.arc_deriv hs t)
  exact h₁

lemma arc_lift_star (hs : 1 ≤ s) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun z => (thA i (P.arc z))ᴴ)
      (-(thA i (P.velocity t) * (thA i (P.arc t))ᴴ)) t := by
  simp only [← thA_conjTranspose,← map_mul,← map_neg]
  let L := (thA (α:=α) (d:=d) i).toLinearMap
  have h₁ := (L.restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t (P.arc_deriv_star hs t)
  exact h₁

lemma arc_rotation (hs : 1 ≤ s) (t : ℝ) (b : Fin N) :
    HasDerivAt (fun u => (P.arc u)ᴴ * siteHom α _ (V.T b) * P.arc u)
      (adM ((P.arc t)ᴴ * siteHom α _ (V.T b) * P.arc t) (P.velocity t)) t := by
  refine (((P.arc_deriv_star hs t).mul_const _).mul (P.arc_deriv hs t)).congr_deriv ?_
  simp only [ad_apply,Matrix.mul_assoc,Matrix.neg_mul]
  abel

private lemma comparison {M C T L m u : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hL : 0 ≤ L) (hu : u ≤ 1) (s : ℕ) :
    (2*L*M*T*(1+m)*((s:ℝ)⁻¹*C)*(1+T)+m^2*(L*M*T)*((s:ℝ)⁻¹*C*(2+T)))*u ≤
    L*T*C*(4+3*T)*(1+m)^2/s*M := by
  refine (mul_le_of_le_one_right (by positivity) hu).trans ?_
  apply sub_nonneg.mp
  ring_nf
  positivity

variable [NeZero d] [Nonempty α] {E : Finset (Fin n)} {X : Fin N → Obs d n}
    {M u : ℝ}

theorem compare_pass (hv : 0 < V.cT) (hc : P.Cubic) (hs : 1 ≤ s) (hu : (s:ℝ) ≤ u)
    (ha : Adjoint V X) (he : ∀ a, OnSites E (X a))
    (hm : 0 ≤ M) (hx : ∀ a, ‖X a‖ ≤ M) (b : Fin N) :
    ‖pass (P.gate u) E (siteHom α _ (X b)) -
      amplify V X ((P.gate u).Rᴴ * siteHom α _ (V.T b) * (P.gate u).R)‖ ≤
      rotationCost V h * (1+(E.card:ℝ))^2 / s * M := by
  let Z (i : Fin n) (t : ℝ) := thA i (P.arc t)
  let K (i : Fin n) (t : ℝ) := thA i (P.velocity t)
  let Y := fun t => (P.arc t)ᴴ * siteHom α _ (V.T b) * P.arc t
  let L := amplify (α:=α) V X
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hu' : 0 < u := hs'.trans_le hu
  have hz := (div_le_one hu').mpr hu
  have ht := Turn.cost_nonneg V
  have hl := liftCost_nonneg V
  have hk := velocityCost_nonneg hv P.pos
  have hq (i : Fin n) (t : ℝ) : (Z i t)ᴴ * Z i t = 1 := by
    rw [show Z i t = _ from rfl,← thA_conjTranspose,← map_mul,P.arc_unit hs,map_one]
  have h₀ (i : Fin n) : Z i 0 = 1 := by simp only [Z,P.arc_zero,map_one]
  have hg (t : ℝ) (he' : t ∈ Set.Icc (0:ℝ) (s/u)) :=
    P.near_velocity hv hc hs ((abs_of_nonneg he'.1).le.trans (he'.2.trans hz))
  have h₁ : L (Y 0) = siteHom α _ (X b) := by
    simp only [Y,L,P.arc_zero,conjTranspose_one,one_mul,mul_one]
    exact amplify_site hv X b
  have h₂ : P.arc (s/u) = (P.gate u).R := by
    rw [P.arc_eq hs (by positivity),div_div_cancel₀ hs'.ne']
  have h₃ : ∀ t ∈ Set.Icc (0:ℝ) (s/u), ‖L (Y t)‖ ≤ liftCost V * M * Turn.cost V ∧
      ∃ A, HasDerivAt (fun t => L (Y t)) A t ∧
      ‖A - adM (L (Y t)) (∑ j ∈ E, K j t)‖ ≤
      2*liftCost V*M*Turn.cost V*(1+(E.card:ℝ))*((s:ℝ)⁻¹*velocityCost V h)*(1+Turn.cost V) := by
    intro t hh
    refine ⟨(amplify_bound hx V _).trans (mul_le_mul_of_nonneg_left
      ((sandwich_norm (P.arc_unit hs t) _).trans ((norm_siteHom _ _).trans (site_size V b)))
      (by positivity)),L (adM (Y t) (P.velocity t)),?_,?_⟩
    · exact (L.restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (P.arc_rotation hs t b)
    exact (hg t hh).lift_bound (P.arc_unit hs t) ha he hm hx b
  have h₄ := arc_comparison (K:=K) (div_pos hs' hu').le hq h₀ (P.arc_lift hs)
    (P.arc_lift_star hs) (by positivity :
      0 ≤ (s:ℝ)⁻¹*velocityCost V h*(2+Turn.cost V))
    (fun t hh i j hi => (hg t hh).off_bound (P.arc_unit hs t) hi) E h₃
  rw [h₁] at h₄
  simp only [Y,Z,h₂] at h₄
  exact h₄.trans (comparison (Nat.cast_nonneg _) hm hk ht hl hz s)

end Kpz.ThermalCurrent.Quadratic

