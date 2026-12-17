import Kpz.YangianCorrected.PairExchange

/-!
# Total-spin Casimir on the two auxiliary factors

In Cartesian normalization the splitting operator differs from the
Casimir by a scalar. The sector equations below are the two sides of the
spectral decomposition needed by the analytic interchange estimate.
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


open Doublet

section
variable {A : Type} [Ring A] [Algebra ℂ A]

lemma total_square (R : GlRel A 2 s) (S : GlRel A 2 t)
    (hc : ∀ i k l h, Commute (R.g i k) (S.g l h)) :
    ∑ i, cartesian (generators R + generators S) i * cartesian (generators R + generators S) i =
    offset s t • (1:A) + icOm R.g S.g := by
  have hs := R.tr
  have ht := S.tr
  simp only [Fin.sum_univ_two] at hs ht
  have he := congrArg₂ (·*·) hs ht
  rw [smul_mul_assoc,mul_smul_comm,one_mul,smul_smul] at he
  apply smul_right_injective A (by norm_num : (4:ℂ) ≠ 0)
  dsimp only
  rw [cartesian_square,smul_add,smul_smul,offset,mul_div_cancel₀ _ (by norm_num : (4:ℂ) ≠ 0)]
  have hu (a b c d) : S.g a b * R.g c d = R.g c d * S.g a b := (hc _ _ _ _).symm.eq
  have hr := generators_square R
  have hk := generators_square S
  simp only [generators,Pi.add_apply,icOm,Fin.sum_univ_two,two_mul,add_mul,mul_add,
    sub_mul,mul_sub,hu] at hr hk he ⊢
  linear_combination (norm := module) hr + hk - (2:ℂ) • he

end

def auxiliarySpin (s t : ℕ) := cartesian (symA s t + symB s t)

lemma cas (s t : ℕ) :
    Doublet.casimir (auxiliarySpin s t) =
    offset s t • (1:PairM (SymIdx 2 s) (SymIdx 2 t)) +
      icOm (LA2 2 s t).g (LB2 2 s t).g :=
  total_square _ _ (separated s t)

lemma on_sector (hs : t ≤ s) (i : Fin (t+1)) :
    Doublet.casimir (auxiliarySpin s t) * sector s t i =
      (totalCas ((s:ℝ)-t) i:ℂ) • sector s t i := by
  rw [cas,add_mul,smul_mul_assoc,one_mul,← sector_shift,add_smul,add_comm,
    sector,P2,(spec2 2 s t).eig (sector_valid hs i)]

lemma sector_on (hs : t ≤ s) (i : Fin (t+1)) :
    sector s t i * Doublet.casimir (auxiliarySpin s t) =
      (totalCas ((s:ℝ)-t) i:ℂ) • sector s t i := by
  rw [cas,mul_add,mul_smul_comm,mul_one,← sector_shift,add_smul,add_comm,
    sector,P2,(spec2 2 s t).eig' (sector_valid hs i)]

end Kpz.Yangian.Corrected.Symmetric.Pair

