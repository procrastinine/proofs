import Kpz.ThermalRegister.TracePair
import Kpz.ThermalRegister.CutBoxCompress

/-!
# The same sweep in two cut boxes

When an observable is padded with identity sites, an outward sweep on
the new sites cancels before reaching its support. The resulting
intertwining is exact for both orientations and arbitrary registers.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Auxiliary

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} {ε β : ℝ}

variable {r m : ℕ} [NeZero d]

lemma pad_layer_first (X : Joint α d m) :
    pad n k (eA2 γ X) = eA2 γ (pad n k X) := by
  refine ext_blocks fun ⟨a,b⟩ ⟨a',b'⟩ => ?_
  have f {t : ℕ} (Z : Joint α d t) :
      block (a,b) (a',b') (eA2 γ Z) = if b = b' then block a a' Z else 0 := by
    ext i j
    by_cases he : b = b' <;> simp [block_apply,eA2_apply,he]
  rw [block_pad,f,f,block_pad]
  split <;> simp

lemma pad_layer_second (X : Joint γ d m) :
    pad n k (eB2 α X) = eB2 α (pad n k X) := by
  refine ext_blocks fun ⟨a,b⟩ ⟨a',b'⟩ => ?_
  have f {t : ℕ} (Z : Joint γ d t) :
      block (a,b) (a',b') (eB2 α Z) = if a = a' then block b b' Z else 0 := by
    ext i j
    by_cases he : a = a' <;> simp [block_apply,eB2_apply,he]
  rw [block_pad,f,f,block_pad]
  split <;> simp

lemma pad_layer_suffix (R : Gate α d) (h : k+m ≤ n) (hl : l ≤ m) :
    pad n k (tailRow (n:=m) R l) = R.Pk (k+l) (m-l) := by
  have hw := Nat.add_sub_of_le hl
  rw [tailRow,← pad_full R hw.le,pad_nested_joint h hw.le,pad_full R (by omega)]

omit [NeZero d] in
lemma Middle.mean {A : Joint (α × γ) d (edges n+1)} (h : Middle n r A) :
    Middle n r (meanTest A) := by
  apply Middle.adjoint
  intro b j hj u v
  have he := congrArg dropFirst (h.adjoint b j hj u v)
  rw [SU_E,← eB2_site (α:=α) (β:=γ),dropFirst_left,dropFirst_right] at he
  exact he

omit [NeZero d] in
lemma Middle.change {A : Joint α d (edges n+1)} (h : Middle n r A) (e : α ≃ γ) :
    Middle n r (relabel e A) := by
  intro b j hj u v
  have he := congrArg (relabel e) (h b j hj u v)
  rw [SU_E,map_mul,map_mul,relabel_site] at he
  exact he

variable [Nonempty α]

lemma Middle.insert {A : Joint γ d (edges n+1)} (h : Middle n r A)
    (R : Gate α d) (b : Bool) : Middle n r (insertSide R b (n+2) A) := by
  cases b
  · rw [insertSide_left]
    exact (h.left R).change _
  · exact h.right R

theorem boxPad_insert (R : Gate α d) (b : Bool) (h : m ≤ n)
    (A : Joint γ d (edges m+1)) :
    boxPad m n (insertSide R b (m+2) A) =
      insertSide R b (n+2) (boxPad m n A) := by
  have hf := boxFits h
  have hl : m+2 ≤ edges m+1 := by unfold edges; omega
  cases b
  · have ha : ∀ i : Fin (edges n+1), i.val < n-m →
        (SU γ i).Comm (boxPad m n A) := fun i hi => pad_site_away i (Or.inl hi) _
    rw [insertSide_left,insertSide_left,includeLeft_apply,
      truncate_left R (by omega) (by omega) ha,relabel_turn,relabel_turn,
      swap_left,swap_right,swap_left,swap_right]
    simp only [boxPad,turnBy,pad_mul _ _ hf,pad_star,pad_layer_first,pad_layer_second,
      pad_partial R hf hl,show n+2-(n-m) = m+2 by omega]
  · have ha : ∀ i : Fin (edges n+1), n-m+(edges m+1) ≤ i.val →
        (SU γ i).Comm (boxPad m n A) := fun i hi => pad_site_away i (Or.inr hi) _
    have hp : n+2 ≤ n-m+(edges m+1) := by omega
    rw [insertSide_right,insertSide_right,includeRight_apply,
      truncate_right R hp hf ha]
    simp only [boxPad,turnBy,pad_mul _ _ hf,pad_star,pad_layer_first,pad_layer_second,
      pad_layer_suffix R hf hl,show n-m+(m+2) = n+2 by omega,
      show n-m+(edges m+1)-(n+2) = edges m+1-(m+2) by omega]

end Kpz.ThermalTransport.Auxiliary
