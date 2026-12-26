import Kpz.WeakField.Project

/-!
# Norms of a centered test and its product with spin

A variance bound under a second tilt gives a fourth-moment bound.
Centering a test adds only a scalar to the Gibbs exponent, so the
same variance estimate controls both projections.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.Yangian.Periodic Kpz.Setting
open Kpz.Yangian hiding centered
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.WeakField

open Kpz.ThermalTransport Kpz.ThermalTransport.Weighted Kpz.Singlet
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H T Q X J : Matrix ι ι ℂ} {β L B : ℝ}

def Controlled (T X : Matrix ι ι ℂ) (B L : ℝ) :=
  ∀ u : ℝ, |u| ≤ 1 → |(connected (tilt T 1 X u) 1 X X).re| ≤ B * L

lemma test_norm (hT : Tᴴ = T) (hx : Xᴴ = X) (hL : 0 < L) (hb : Controlled T X B L) :
    ‖perSite T 1 L (centered T 1 X)‖^2 ≤ B := by
  rw [norm_perSite _ _ _ hT hL,herm_center hT hx,center_pair hT,div_le_iff₀ hL]
  have h := (le_abs_self _).trans (hb 0 (by norm_num))
  simpa only [connected,tilt_gibbs] using h

omit [Nonempty ι] in
lemma tilt_center (T X : Matrix ι ι ℂ) (u : ℝ) :
    tilt T 1 (centered T 1 X) u = tilt T 1 X u - ((u:ℂ)*gibbs T 1 X) • 1 := by
  rw [tilt,tilt,centered,smul_sub,← add_sub_assoc,← Complex.coe_smul u (gibbs T 1 X • _),
    smul_smul]

lemma centered_fourth (hT : Tᴴ = T) (hx : Xᴴ = X) (hc : Commute T X)
    (hL : 1 ≤ L) (hb : Controlled T X B L) :
    (gibbs T 1 ((centered T 1 X)^4)).re ≤ 24 * Real.exp B * L^2 := by
  refine fourth_moment hT (herm_center hT hx) (comm_center T hc)
    (by rw [mean_center hT]; rfl) (zero_lt_one.trans_le hL) ?_
  intro u hu
  have hu' : |u| ≤ 1 := (abs_le.mpr hu).trans
    (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hL))
  rw [tilt_center]
  have he (Y Z : Matrix ι ι ℂ) (c : ℂ) :
      connected (tilt T 1 X u - c • 1) 1 Y Z = connected (tilt T 1 X u) 1 Y Z := by
    simp only [connected,scalar_gibbs]
  rw [he,centered,shift_pair (tilt_herm hT hx _ _)]
  exact hb u hu'

lemma product_norm (hT : Tᴴ = T) (hq : Qᴴ = Q) (hx : Xᴴ = X) (hc : Commute T Q)
    (hc' : Commute T X) (hqx : Commute Q X) (hL : 1 ≤ L)
    (hb : Controlled T Q B L) (hb' : Controlled T X B L) :
    ‖perSite T 1 L (centered T 1 Q * centered T 1 X)‖^2 ≤ 24 * Real.exp B * L := by
  exact product_bound hT (herm_center hT hq) (herm_center hT hx)
    (comm_center T (comm_center T hqx.symm).symm) (zero_lt_one.trans_le hL)
    (centered_fourth hT hq hc hL hb) (centered_fourth hT hx hc' hL hb')

end Kpz.WeakField
