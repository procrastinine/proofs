module

public import Quench.Potts.Marks.BoxPositive

/-!
# Moments of column magnetization in a finite patch

For a column the squared norm of its average spin is a double
average of normalized equalities. Averaging a power of that scalar
over the columns gives an observable invariant under both reflections.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus

open Heat FK
variable {C : Type*} {n m j b k : ℕ}

theorem interval_rev (f : Fin j → ℝ) :
    intervalMean j (fun i => f i.rev) = intervalMean j f :=
  congrArg ((j:ℝ)⁻¹ * ·) (Equiv.sum_comp Fin.revPerm f)

theorem interval_positive {A : Type*} [AddCommGroup A] {f : Fin j → A → ℝ}
    (hf : ∀ i, PositiveFourier (f i)) :
    PositiveFourier (fun x => intervalMean j (fun i => f i x)) :=
  (PositiveFourier.sum _ fun i _ => hf i).scale _ (by positivity)

theorem interval_pow [NeZero j] (f : Fin j → ℝ) (hf : ∀ i, 0 ≤ f i) (b : ℕ) :
    intervalMean j f ^ b ≤ intervalMean j (fun i => f i ^ b) := by
  have h₁ : (∑ _ : Fin j, (j:ℝ)⁻¹) = 1 := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne j))]
  have hh := (convexOn_pow b).map_sum_le (p := f) (fun _ _ => by positivity) h₁
    (fun i _ => hf i)
  simp only [intervalMean,smul_eq_mul,← mul_sum] at hh ⊢
  exact hh

variable [Fintype C] [DecidableEq C]

def columnSquare (x : Fin j → C) :=
  intervalMean j fun i => intervalMean j fun k => FK.bond (i,k) x

theorem columnSquare_rev (x : Fin j → C) :
    columnSquare (fun i => x i.rev) = columnSquare x := by
  unfold columnSquare
  change intervalMean j (fun i => intervalMean j (fun k => FK.bond (i.rev,k.rev) x)) = _
  refine Eq.trans ?_ (interval_rev (fun i => intervalMean j (fun k => FK.bond (i,k) x)))
  exact intervalMean_ext fun i => interval_rev (fun k => FK.bond (i.rev,k) x)

theorem columnSquare_perm (x : Fin j → C) (g : Equiv.Perm C) :
    columnSquare (fun i => g (x i)) = columnSquare x := by
  simp [columnSquare,FK.bond,δ]

def columnMoment (C : Type*) [Fintype C] [DecidableEq C] (j b : ℕ) : BoxMark C j where
  read z := intervalMean j fun p => (columnSquare fun i => z i p)^b
  revTime z := intervalMean_ext fun p => congrArg (· ^ b) (columnSquare_rev fun i => z i p)
  revSpace z := interval_rev (fun p => (columnSquare fun i => z i p)^b)

theorem columnMoment_neutral (j b : ℕ) (g : Equiv.Perm C) :
    (columnMoment C j b).neutral g := fun z =>
  intervalMean_ext fun p => congrArg (· ^ b) (columnSquare_perm (fun i => z i p) g)

theorem columnMoment_positive [AddCommGroup C] (hq : 1 < q C) (j b : ℕ) :
    PositiveFourier (columnMoment C j b).read := by
  have he : PositiveFourier (fun x : Fin j → C => columnSquare x) := by
    unfold columnSquare
    exact interval_positive fun i => interval_positive fun k =>
      PositiveFourier.difference (i,k) hq
  let φ : Fin j → (ArrayAt C j j →+ (Fin j → C)) := fun p =>
    { toFun z i := z i p, map_zero' := rfl, map_add' _ _ := rfl }
  exact interval_positive fun p => (he.pow b).pull (φ p)

end Quench.Potts.SpinTorus
