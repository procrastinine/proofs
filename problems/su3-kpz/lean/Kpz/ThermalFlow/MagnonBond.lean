import Kpz.ThermalFlow.MagnonSimple
import Kpz.Yangian.RationalSquare

/-!
# The hopping coefficient forced by the two-site test

On a polarized pair, applying the test to the simple lowering
fixes the antisymmetric combination of the two localized states.
Invariance fixes the symmetric combination. Together these give
the exact hopping matrix on a bond.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian.Magnon

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K}
    {x : Matrix (Fin d) Unit ℂ} {ν u ρ : I → ℝ} {f : K → ℕ} {h : Two d}

open RootBasis Kpz.ThermalCurrent RootConstruction

/-- A polarized site projection and one simple lowering, with the
actions of the bond on both localized excitations. -/
structure Hopping (h : Two d) (p F : One d) (κ : ℝ) : Prop where
  herm : pᴴ = p
  idem : p * p = p
  site : p ≠ 0
  lowers : F * p ≠ 0
  orthogonal : p * F = 0
  top : ∃ z : ℂ, h * (p ⊗ₖ p) = z • (p ⊗ₖ p)
  left : adM h (F ⊗ₖ 1) * (p ⊗ₖ p) =
    (κ:ℂ) • ((1 ⊗ₖ F - F ⊗ₖ 1) * (p ⊗ₖ p))
  right : adM h (1 ⊗ₖ F) * (p ⊗ₖ p) =
    (κ:ℂ) • ((F ⊗ₖ 1 - 1 ⊗ₖ F) * (p ⊗ₖ p))

private lemma hopping_left {κ σ : ℝ} {p F : One d} {e : ℂ}
    (hk : 0 < κ) (he : h * (p ⊗ₖ p) = e • (p ⊗ₖ p))
    (ht : adM h (oriented V F) = (σ:ℂ) • contrast F) (hi : OnSite h F)
    (ha : oriented V F * (p ⊗ₖ p) = -(κ:ℂ) • (contrast F * (p ⊗ₖ p))) :
    adM h (F ⊗ₖ 1) * (p ⊗ₖ p) = ((σ / (2*κ) : ℝ):ℂ) •
      ((1 ⊗ₖ F - F ⊗ₖ 1) * (p ⊗ₖ p)) := by
  have hd : adM h (contrast F) = (2:ℂ) • adM h (F ⊗ₖ 1) := by
    have hc := ad_eq_zero hi
    rw [total_apply,map_add] at hc
    rw [contrast_apply,map_sub,eq_neg_of_add_eq_zero_right hc,sub_neg_eq_add,two_smul]
  have hz := congrArg (fun M => M * (p ⊗ₖ p)) ht
  rw [ad_apply,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,he,Matrix.mul_smul,
    ha,Matrix.mul_smul,smul_comm e,← smul_sub,← Matrix.mul_smul,← he,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.sub_mul,← ad_apply,hd,
    Matrix.smul_mul,smul_smul,Matrix.smul_mul,contrast_apply,neg_mul] at hz
  rw [neg_smul,neg_eq_iff_eq_neg,← smul_neg,← Matrix.neg_mul,neg_sub] at hz
  have hk' : (κ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  apply smul_right_injective _ (mul_ne_zero hk' (two_ne_zero : (2:ℂ) ≠ 0))
  dsimp only
  rw [hz,smul_smul,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,
    mul_comm (κ:ℂ),mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hk')]

theorem simple_hopping (hx : R.HighestColumn ν x) (fr : RootFrame R ρ)
    (D : SimpleRoots R K) (i : K) (hk : 0 < R.values ν (D.α i))
    (hi : Invariant V h) (hh : hᴴ = h) {σ : ℝ}
    (ht : ∀ a, Test V h σ (V.T a)) :
    Hopping h (vacuum x) (R.F (D.α i)) (σ / (2*R.values ν (D.α i))) := by
  let a := D.α i
  have : Nonempty J := ⟨a⟩
  obtain ⟨w,hw⟩ := fr.chamber
  obtain ⟨e,he⟩ := top_energy hx hw fr.positive.ne' hi hh
  have hn := vacuum_ne_zero hx.nonzero
  have hF : R.F a ∈ lieImage V := lieImage_star (R.root a)
  have ht' : adM h (oriented V (R.F a)) = (σ:ℂ) • contrast (R.F a) := by
    obtain ⟨b,hb⟩ := hF
    rw [← hb,test_span ht]
  have ha : oriented V (R.F a) * (vacuum x ⊗ₖ vacuum x) = -(R.values ν a:ℂ) •
      (contrast (R.F a) * (vacuum x ⊗ₖ vacuum x)) := by
    rw [contrast_apply,Matrix.sub_mul,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul]
    exact oriented_action hx fr D i
  have hm := hi.onSite_image hF
  have hl := hopping_left hk he ht' hm ha
  refine ⟨vacuum_herm _,vacuum_idem hx.nonzero,hn,?_,vacuum_lower hx _,⟨e,he⟩,hl,?_⟩
  · apply (vacuum_weight hx).lower_ne_zero hn fr.positive (D.faithful _)
    simpa only [values,mul_comm] using hk
  · have hc := ad_eq_zero hm
    rw [total_apply,map_add] at hc
    rw [eq_neg_of_add_eq_zero_right hc,Matrix.neg_mul,hl,← smul_neg,← Matrix.neg_mul,neg_sub]

end Kpz.Yangian.Magnon
