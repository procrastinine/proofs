import Kpz.ThermalRegister.CutSplit
import Kpz.YangianRange.Compression

/-!
# Enlarging a cut box by equal margins

The central bond is translated by the left margin. Padding preserves
and reflects both the central support and the two half algebras.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

variable [NeZero d] {m L o r : ℕ}

omit [Fintype α] [DecidableEq α] in
lemma pad_inj (h : o+m ≤ L) : Function.Injective (pad (α:=α) (d:=d) (m:=m) L o) := by
  intro A B he
  exact ext_blocks fun i j => Yangian.Range.pad_injective h (congrArg (block i j) he)

lemma pad_site_iff (h : o+m ≤ L) (i : Fin m) (j : Fin L) (hj : j.val = o+i.val)
    (X : Joint α d m) :
    (SU α j).Comm (pad L o X) ↔ (SU α i).Comm X := by
  have he (u v : Fin d) :
      pad L o ((SU α i).E u v) = (SU α j).E u v := by
    rw [SU_E,pad_site,padL_loc h 0 i j hj,SU_E]
  simp only [MU.Comm,← he,← pad_mul _ _ h,(pad_inj h).eq_iff]

lemma pad_site_away (j : Fin L) (hj : j.val < o ∨ o+m ≤ j.val) (X : Joint α d m) :
    (SU α j).Comm (pad L o X) := by
  intro u v
  rw [SU_E]
  apply commutes_site_blocks.mpr
  intro a c
  rw [block_pad]
  rcases hj with h|h
  · exact pad_after _ j h u v
  · exact pad_before _ j h u v

def boxPad (m n : ℕ) : Joint α d (edges m+1) →ₗ[ℂ] Joint α d (edges n+1) :=
  pad (edges n+1) (n-m)

lemma boxFits (h : m ≤ n) : n-m + (edges m+1) ≤ edges n+1 := by
  unfold edges
  omega

def boxStar (h : m ≤ n) : Joint α d (edges m+1) →⋆ₐ[ℂ] Joint α d (edges n+1) where
  toFun := boxPad m n
  map_zero' := map_zero _
  map_one' := pad_one
  map_add' := map_add _
  map_mul' X Y := pad_mul X Y (boxFits h)
  map_star' X := pad_star X
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one,map_smul,Algebra.algebraMap_eq_smul_one]
    exact congrArg (z • ·) pad_one

omit [DecidableEq α] in
lemma boxPad_mul (h : m ≤ n) (A B : Joint α d (edges m+1)) :
    boxPad m n (A * B) = boxPad m n A * boxPad m n B := pad_mul _ _ (boxFits h)

omit [Fintype α] [DecidableEq α] in
lemma boxPad_star (A : Joint α d (edges m+1)) :
    boxPad m n Aᴴ = (boxPad m n A)ᴴ := pad_star _

omit [Fintype α] [DecidableEq α] in
lemma boxPad_inj (h : m ≤ n) : Function.Injective (boxPad (α:=α) (d:=d) m n) :=
  pad_inj (boxFits h)

lemma boxPad_site_iff (h : m ≤ n) (i : Fin (edges m+1)) (j : Fin (edges n+1))
    (hj : j.val = n-m+i.val) (X : Joint α d (edges m+1)) :
    (SU α j).Comm (boxPad m n X) ↔ (SU α i).Comm X :=
  pad_site_iff (boxFits h) i j hj X

lemma boxPad_avoid_iff (h : m ≤ n) {P : Fin (edges m+1) → Prop} {Q : Fin (edges n+1) → Prop}
    (he : ∀ i j, j.val = n-m+i.val → (P i ↔ Q j)) (X : Joint α d (edges m+1)) :
    (∀ j, Q j → (SU α j).Comm (boxPad m n X)) ↔ (∀ i, P i → (SU α i).Comm X) := by
  have hf := boxFits h
  constructor
  · intro hA i hi
    let j : Fin (edges n+1) := ⟨n-m+i.val,by omega⟩
    exact (boxPad_site_iff h i j rfl X).mp (hA j ((he i j rfl).mp hi))
  · intro hA j hj
    by_cases ha : j.val < n-m ∨ n-m + (edges m+1) ≤ j.val
    · exact pad_site_away _ ha X
    let i : Fin (edges m+1) := ⟨j.val-(n-m),by omega⟩
    have hi : j.val = n-m + i.val := by dsimp [i]; omega
    exact (boxPad_site_iff h i j hi X).mpr (hA i ((he i j hi).mpr hj))

lemma boxPad_half (h : m ≤ n) (b : Bool) (X : Joint α d (edges m+1)) :
    Half b (n+2) (boxPad m n X) ↔ Half b (m+2) X := by
  apply boxPad_avoid_iff h
  intro i j he
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

lemma boxPad_middle (h : m ≤ n) (r : ℕ) (X : Joint α d (edges m+1)) :
    Middle n r (boxPad m n X) ↔ Middle m r X := by
  apply forall_congr'
  intro b
  apply boxPad_avoid_iff h
  intro i j he
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

end Auxiliary
end Kpz.ThermalTransport
