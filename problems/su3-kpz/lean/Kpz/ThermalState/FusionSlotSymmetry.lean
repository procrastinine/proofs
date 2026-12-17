import Kpz.ThermalState.FusionPermutation

/-!
# Invariance of the physical path for an arbitrary auxiliary module

The permutation proof applies to any family of matrix units satisfying
the Lie brackets. The auxiliary factor need not itself be built by
fusion.
-/

noncomputable section

open Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Yangian Kpz.ThermalVertex
open Kpz.Profile.Scatter Matrix Finset Equiv
open scoped Topology BigOperators Kronecker

namespace Kpz.ThermalState.Fusion

variable {n d a s b m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    {p q : Fin n}

theorem localized_relations (n : ℕ) {X : Matrix (Fin d) (Fin d) (Mat α)}
    (h : Brackets X X) : Couplings (slotPerm α d n) (localized n X) where
  permute := slot_equivariant (flatten X)
  bracket p q hp := by
    ext ⟨u,x⟩ ⟨v,y⟩
    have ha := slot_swap X hp.symm u v x y
    rw [Equiv.swap_comm q p] at ha
    have hr : (∀ j, j ≠ q → j ≠ p → x j = y j) ↔ (∀ j, j ≠ p → j ≠ q → x j = y j) :=
      ⟨fun e j a b => e j b a,fun e j a b => e j b a⟩
    rw [Matrix.sub_apply,localized_pair X hp,localized_pair X hp.symm,sub_mul,Matrix.sub_apply,
      slot_swap X hp,ha]
    by_cases he : ∀ j, j ≠ p → j ≠ q → x j = y j
    · rw [ite_eq_left he,ite_eq_left (hr.mpr he),ite_eq_left he,ite_eq_left (hr.mpr he)]
      exact congrArg (fun A : Mat α => A u v) (h (x p) (y p) (x q) (y q))
    · rw [ite_eq_right he,ite_eq_right (mt hr.mp he),ite_eq_right he,ite_eq_right (mt hr.mp he)]

lemma scale_factors {R : Type*} [Ring R] [Algebra ℂ R] (u : ℂ)
    (F : Fin n → R) (l : List (Fin n)) :
    (l.map (fun p => u • F p)).prod = u ^ l.length • (l.map F).prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons,List.prod_cons,ih,smul_mul_assoc,mul_smul_comm,smul_smul,
      List.length_cons,pow_succ',List.map_cons,List.prod_cons]

def pathContents (b m : ℕ) (p : Fin (b*m)) := (content p : ℂ)

def slotArgument (b m : ℕ) (z : ℂ) := ((b:ℂ)-m)/2 - Complex.I*z

lemma slot_decomposition (R : RectangleModule α d a s) (z : ℂ) (p : Fin (b*m)) :
    thA p (slotGate R z p) =
      Complex.I • shiftedCoupling (fun j => slotArgument b m z • (1:PairM α (Cfg d (b*m))) +
         localized _ R.centered j) (pathContents b m) p := by
  simp only [slotGate,spectralFactor,map_add,map_smul,map_one,slotShift,slotArgument,
    shiftedCoupling,localized,pathContents,smul_add,smul_smul]
  push_cast
  rw [mul_sub,← mul_assoc Complex.I Complex.I,Complex.I_mul_I]
  module

theorem slot_preservation (R : RectangleModule α d a s) (z : ℂ)
    {v : α × Cfg d (b*m) → ℂ}
    (hv : PathSpace (slotPerm α d (b*m)) (pathContents b m) v) :
    PathSpace (slotPerm α d (b*m)) (pathContents b m)
      (orderedSlots (slotGate R z) *ᵥ v) := by
  have hb : Brackets R.centered R.centered := R.bracket.shift _
  have he := ((localized_relations (b*m) hb).translate (slotArgument b m z)).preserves hv
  intro p
  unfold orderedSlots
  simp_rw [slot_decomposition]
  rw [scale_factors,smul_mulVec,mulVec_smul,he p,smul_comm]

end Kpz.ThermalState.Fusion
