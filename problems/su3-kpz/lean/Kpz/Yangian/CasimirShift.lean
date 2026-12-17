import Kpz.Yangian.QuadraticGate

/-!
# Couplings differing from the tensor Casimir by a scalar

Both the total-spin identity and the orientation of the ordered
pair are insensitive to the scalar shift.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped BigOperators

namespace Kpz.Yangian

variable {N : ℕ} {G : LieAlg N}
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma pair_opposite (A : Rep G ι) (B : Rep G κ) (a : Fin N) :
    adM (pairX A B) (siteR B a) = -adM (pairX A B) (siteL A a) := by
  simp only [pair_ad_left,pair_ad_right,neg_mul,neg_smul,
    Finset.sum_neg_distrib,neg_neg]

def CasimirShift (A : Rep G ι) (B : Rep G κ) (Z : PairM ι κ) : Prop :=
  ∃ c : ℂ, Z = pairX A B + c • 1

namespace CasimirShift

variable {A : Rep G ι} {B : Rep G κ} {Z : PairM ι κ} (h : CasimirShift A B Z)
include h

lemma spin (a : Fin N) : Commute Z (siteL A a + siteR B a) := by
  obtain ⟨c,rfl⟩ := h
  refine Commute.add_left ?_ ((Commute.one_left _).smul_left _)
  change _ * _ = _ * _
  apply sub_eq_zero.mp
  rw [← ad_apply,map_add,pair_opposite,add_neg_cancel]

lemma orientation (a : Fin N) :
    twist G (siteL A) (siteR B) a =
      (-Complex.I / 2) • (Z * siteL A a - siteL A a * Z) := by
  obtain ⟨c,rfl⟩ := h
  rw [← twist_pair,pairY,map_sub,pair_opposite]
  simp only [ad_apply,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  module

theorem exchange {w : ℂ} (hw : Z*Z = w • 1) (u v : ℂ) :
    BlockExchange G (siteL A) (fun x => u • siteL A x) (siteR B)
      (fun x => v • siteR B x) ((u-v) • 1 + Complex.I • Z) := by
  apply BlockExchange.quadratic _ h.spin h.orientation
  exact fun x => by rw [hw]; exact (Commute.one_left _).smul_left _

end CasimirShift

end Kpz.Yangian
