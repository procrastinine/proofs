import Kpz.ModeExclusion.PulseSpin

/-!
# Composing signed spin rows

We index a word from the outside in, which is the reverse of the
matrix-product convention for `applyRows`. Uniqueness of the centred
cut then gives the cocycle and exchange identities simultaneously.
-/
noncomputable section

open Matrix Finset Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.LaxFamily
open scoped InnerProductSpace

namespace Kpz.ModeExclusion.Quantum

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  {T U : Hs d →L[ℂ] Hs d} {A B : Fin n → Hs d}

variable {X : Type}

/-- A choice of signed spin row and the spin transferred through the cut
for each label. -/
structure Collection (X : Type) (S : Kpz.LaxFamily.Setting n d) where
  row : X → Hs d →L[ℂ] Hs d
  cut : X → Fin n → Hs d
  valid : ∀ x, SpinRow S (row x) (cut x)

namespace Collection

variable (F : Collection X S)

def transform (l : List X) := applyRows F.row l.reverse

def spin (l : List X) (i : Fin n) := transferred F.row (fun x => F.cut x i) l.reverse

theorem valid_word (l : List X) : SpinRow S (F.transform l) (F.spin l) := by
  unfold transform spin
  generalize l.reverse = L
  induction L with
  | nil => exact SpinRow.identity S
  | cons x L ih => exact ih.compose (F.valid x)

theorem transform_empty : F.transform [] = 1 := rfl

theorem transform_single (x : X) : F.transform [x] = F.row x := rfl

theorem spin_empty : F.spin [] = 0 := rfl

theorem spin_single (x : X) : F.spin [x] = F.cut x := by
  funext i
  simp [spin, transferred, applyRows]

theorem transform_append (l k : List X) :
    F.transform (l ++ k) = F.transform l * F.transform k := by
  unfold transform
  rw [List.reverse_append]
  generalize k.reverse = K
  induction K with
  | nil => rfl
  | cons x K ih =>
    rw [List.cons_append,applyRows,ih]
    rfl

theorem spin_append (l k : List X) (i : Fin n) :
    F.spin (l ++ k) i = F.spin l i + F.transform l (F.spin k i) := by
  have h := F.valid_word (l ++ k)
  rw [transform_append] at h
  rw [h.unique ((F.valid_word l).compose (F.valid_word k)),add_comm]

theorem commute_word (hc : ∀ x, Commute T (F.row x)) (l : List X) :
    Commute T (F.transform l) := by
  induction l with
  | nil => exact Commute.one_right _
  | cons x l ih =>
    rw [show x::l = [x] ++ l by rfl,transform_append,transform_single]
    exact (hc x).mul_right ih

theorem spin_plane (ht : SpinRow S T A) (hc : ∀ x, Commute T (F.row x))
    (l : List X) (i : Fin n) :
    F.transform l (A i) - A i = T (F.spin l i) - F.spin l i :=
  ht.plane (F.valid_word l) (F.commute_word hc l) i

end Collection

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {a s : ℕ}

def spinCut (hS : IsDefiningSU S) (R : RectangleModule ι d a s)
    (ha : a ≤ d) (ha₁ : 1 ≤ a) (v : ℝ) (i : Fin n) :=
  (R.realGate S hS ha ha₁ v).bn (R.action (S.V.T i)) 0

lemma spin_rectangle (hS : IsDefiningSU S) (R : RectangleModule ι d a s)
    (ha : a < d) (ha₁ : 1 ≤ a) (hs : 1 ≤ s) (v : ℝ) :
    SpinRow S (R.realGate S hS ha.le ha₁ v).Trow (spinCut hS R ha.le ha₁ v) := by
  let G := R.realGate S hS ha.le ha₁ v
  have h := regular_rectangle S R hS ha.le ha₁ hs v
  refine ⟨h,row_multiplicative _ h,G.shComm_Trow,
    fun i => bn_centered G (R.trace_action_zero ha.le (S.V.trace_T i)) _,
    fun _ => G.Trow_mem_H0,fun i => ?_⟩
  rw [Gate.Trow_qv _ (rectangle_eigen S R hS ha ha₁ v i),zero_sub,bn_translate _ _ (-1)]
  unfold spinCut
  abel

end Kpz.ModeExclusion.Quantum

