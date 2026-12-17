import Kpz.ThermalRegister.GradedVertex
import Kpz.ThermalRegister.Words

/-!
# Graded identities for a row

Only words remaining at a common grade can contribute to a block
between sectors of that grade. Inserting the sector resolution after
the first letter proves the reversal formula by induction.
-/

noncomputable section

open Matrix Finset
open scoped Kronecker

namespace Kpz.ThermalRegister

open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

open Kpz.Profile

variable {n : ℕ} {A} {Sec : LaxData.Sectors A.T}
  {g : Fin (Sec.k+1) → ℕ} {D : Fin (Sec.k+1) → ℝ} {R : Gate α d}

theorem word_sum (R : Gate α d) (l : List (Fin n)) (a b : Cfg d n)
    {ι : Type} [Fintype ι] (X : ι → Mat α) :
    word R l a b (∑ i, X i) = ∑ i, word R l a b (X i) := by
  induction l generalizing X with
  | nil => rfl
  | cons j l ih =>
    simp only [word_cons, map_sum, blkM_sum]
    exact ih _

theorem word_zero (R : Gate α d) (l : List (Fin n)) (a b : Cfg d n) :
    word R l a b 0 = (0:Mat α) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [word_cons, map_zero, show blkM (0:PairM α (Fin d)) (a j) (b j) = 0 from rfl]
    exact ih

theorem Down.word (h : Down (A:=A) Sec g R.R)
    (l : List (Fin n)) (a b : Cfg d n) (i j : Fin (Sec.k+1)) (hij : g i < g j) (X : Mat α) :
    Sec.P j (word R l a b (Sec.P i X)) = 0 := by
  induction l generalizing i X with
  | nil =>
    exact Sec.P_orth (fun he => hij.ne (congrArg g he.symm)) X
  | cons t l ih =>
    rw [word_cons, ← Sec.sum_apply (blkM _ _ _), word_sum, map_sum]
    refine sum_eq_zero fun k _ => ?_
    rcases lt_or_ge (g i) (g k) with hk | hk
    · rw [h i k hk, word_zero, map_zero]
    exact ih k (hk.trans_lt hij) _

theorem Graded.word_pair (h : Graded (A:=A) Sec g D R.R) (l : List (Fin n))
    (a b : Cfg d n) (i j : Fin (Sec.k+1)) (hij : g i = g j) (X Y : Mat α) :
    (D j:ℂ) * pairing (word R l a b (Sec.P i X)) (Sec.P j Y) =
      (D i:ℂ) * pairing (Sec.P i X) (word (inverseGate R) l.reverse b a (Sec.P j Y)) := by
  induction l generalizing i X with
  | nil =>
    change (D j:ℂ) * pairing (Sec.P i X) (Sec.P j Y) =
      (D i:ℂ) * pairing (Sec.P i X) (Sec.P j Y)
    by_cases he : i = j
    · rw [he]
    rw [pairing_proj A, Sec.P_orth he]
    simp [pairing]
  | cons t l ih =>
    rw [word_cons, List.reverse_cons, word_last, ← Sec.sum_apply (blkM (vcj _ (Sec.P i X)) _ _),
      ← Sec.sum_apply (word (inverseGate R) l.reverse b a (Sec.P j Y)), word_sum,
      map_sum, blkM_sum, pairing_sum, pairing_sum', mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy (g i) (g k) with hk | hk | hk
    · have hr : Down (A:=A) Sec g (inverseGate R).R := h.backward
      rw [h.forward i k hk, word_zero, hr.word _ _ _ j k (hij ▸ hk), map_zero]
      simp [pairing, show blkM (0:PairM α (Fin d)) (b t) (a t) = 0 from rfl]
    · rw [ih k (hk.symm.trans hij), pairing_proj A _ _ _ k]
      exact h.pair i k hk X _ (a t) (b t)
    · have hr : Down (A:=A) Sec g (inverseGate R).R := h.backward
      rw [← pairing_proj A _ _ _ j, h.forward.word _ _ _ k j (hij ▸ hk),
        pairing_proj A _ _ Sec i, hr k i hk]
      simp [pairing]

theorem Graded.row [NeZero d] (h : Graded (A:=A) Sec g D R.R) :
    Graded (A:=A) Sec g D (R.Ug (r:=n)) := by
  have hr : Down (A:=A) Sec g (inverseGate R).R := h.backward
  have h₁ : ∀ (a b : Cfg d n) (X : Mat α), blkM (vcj R.Ug X) a b = word R (lI n) a b X :=
    fun _ _ _ => word_coefficient R _ (lI_nodup n) _ _ (fun k hk => (hk (mem_lI k)).elim) _
  have h₂ : ∀ (a b : Cfg d n) (X : Mat α), blkM (vcj R.Ugᴴ X) a b =
      word (inverseGate R) (lI n).reverse a b X := by
    intro a b X
    rw [← word_coefficient _ _ (List.nodup_reverse.mpr (lI_nodup n)) _ _
      (fun k hk => (hk (List.mem_reverse.mpr (mem_lI k))).elim), inverse_word]
    rfl
  constructor
  · intro i j hij X a b
    rw [h₁]
    exact h.forward.word _ _ _ _ _ hij X
  · intro i j hij X a b
    rw [h₂]
    exact hr.word _ _ _ _ _ hij X
  intro i j hij X Y a b
  rw [h₁, h₂]
  exact h.word_pair _ _ _ _ _ hij X Y

end Kpz.ThermalRegister
