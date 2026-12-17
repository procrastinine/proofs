import Kpz.YangianCorrected.PairLines

/-!
# The disjoint actions on the simultaneous exchange space
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric.Pair
open Fundamental Fundamental.Braid Kpz.Rows.Finite
attribute [local instance 100] LieRing.ofAssociativeRing
variable {s t : ℕ}

open Mixed PowerSeries Kpz.Profile.Cut

variable {α : Type} [Fintype α] [DecidableEq α]
variable {q j : Triple (Mat α)} {M : ℕ → Block (Mat α)}


lemma lifted_passive (q : Triple (Mat α)) (s t : ℕ) :
    Stable (site s t q) (lifted α s t) := by
  apply stable_of_coeff
  intro n i
  rw [lifted,coeff_map]
  exact aux_site_comm _ _

lemma direct_passive (M : ℕ → Block (Mat α)) (s t : ℕ) :
    Stable (twoSpin α s t) (direct M s t) := by
  apply stable_of_coeff
  intro n i
  rw [direct,coeff_map,twoSpin,site_eq,Function.comp_apply,firstTwo]
  apply Mixed.ext_entry
  intro a b
  rw [entry_mul_aux,entry_aux_mul]
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,Mixed.left,entry_extend,sitSpin,Function.comp_apply]
  exact aux_site_comm _ _

lemma indirect_passive (M : ℕ → Block (Mat α)) (s t : ℕ) :
    Stable (oneSpin α s t) (indirect M s t) := by
  apply stable_of_coeff
  intro n i
  rw [indirect,coeff_map,oneSpin,reg_eq,Function.comp_apply,firstTwo]
  apply Mixed.ext_entry
  intro a b
  rw [entry_mul_aux,entry_aux_mul]
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,Mixed.right,entry_extend,regSpin,Function.comp_apply]
  exact (aux_site_comm _ _).symm

theorem exchanges (hm : Solution q j M) (hs : t < s) (ht : 0 < t) :
    Three (oneSpin α s t) (twoSpin α s t) (site s t q) (site s t j)
      (Braid.slope s) (Braid.slope t) (lifted α s t) (direct M s t) (indirect M s t) where
  pair := aux_sends α hs
  first := direct_sends hm (ht.trans hs) t
  second := indirect_sends hm ht s
  pair_r := lifted_passive q s t
  pair_j := lifted_passive j s t
  first_p := direct_passive M s t
  second_q := indirect_passive M s t
  apart _ _ := sub_eq_zero.mpr (aux_site_comm _ _)

lemma moved_spin {A B : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (R : GlRel A 2 s) (f : A →ₐ[ℂ] B) : Spin (f ∘ generators R) := by
  have he : f ∘ generators R = generators (R.map f) := by
    funext a
    cases a <;> simp only [Function.comp_apply,generators,map_sub,GlRel.map_g]
  rw [he]
  exact generators_spin _

lemma rates (j : Triple (Mat α)) (hs : t < s) (ht : 0 < t) :
    Distinct (oneSpin α s t) (twoSpin α s t) (site s t j) (Braid.slope s) (Braid.slope t) where
  spin₁ := moved_spin (LA2 2 s t) _
  spin₂ := moved_spin (LB2 2 s t) _
  herm₁ a := by
    rw [oneSpin,reg_eq,Function.comp_apply,Function.comp_apply,regSpin,Function.comp_apply,
      Function.comp_apply,firstTwo,star_auxHom,← star_eq_conjTranspose,
      star_auxHom,← star_eq_conjTranspose,← leftGen,left_star]
  herm₂ a := by
    rw [twoSpin,site_eq,Function.comp_apply,Function.comp_apply,sitSpin,Function.comp_apply,
      Function.comp_apply,firstTwo,star_auxHom,← star_eq_conjTranspose,
      star_siteHom,← star_eq_conjTranspose,left_star]
  apart a b := sub_eq_zero.mpr (((show Commute (symA s t a) (symB s t b)
    from (spins_separate s t).mul a b).map (firstTwo _ _ α)).eq)
  apart₁ _ _ := sub_eq_zero.mpr (aux_site_comm _ _)
  apart₂ _ _ := sub_eq_zero.mpr (aux_site_comm _ _)
  nz₁ := slope_ne (ht.trans hs)
  nz₂ := slope_ne ht
  diff := slope_distinct hs.ne'

lemma compact_site (hc : Compact q j) (s t : ℕ) :
    Compact (site s t q) (site s t j) where
  zero _ := by simp only [site,lastOnly,Function.comp_apply,star_siteHom,← star_eq_conjTranspose,hc.zero]
  one _ := by simp only [site,lastOnly,Function.comp_apply,star_siteHom,← star_eq_conjTranspose,hc.one,map_neg]

end Kpz.Yangian.Corrected.Symmetric.Pair

