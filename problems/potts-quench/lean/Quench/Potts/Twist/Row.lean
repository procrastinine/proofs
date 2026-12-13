module

public import Quench.Potts.RowBasis

/-!
# Potts rows with arbitrary spatial colour permutations

On following the successor of a site we read its colour through a
permutation on the bond. This includes a single twist around a ring.
Because every bond transports both colours of an equality test in the
same way, the usual local exchange still cancels round each cycle.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Matrix

/-- The spatial successor with its bond permutations. -/
structure Twist (J C : Type*) where
  next : Equiv.Perm J
  link : J → Equiv.Perm C

namespace Twist

variable {J C : Type*}

/-- A periodic row without a defect. -/
def plain (C : Type*) (s : Equiv.Perm J) : Twist J C := ⟨s, fun _ => 1⟩

variable (D : Twist J C)

/-- Physical translation sends a basis configuration a to advance a. -/
def advance : Equiv.Perm (J → C) where
  toFun a i := D.link i (a (D.next i))
  invFun b j := (D.link (D.next.symm j)).symm (b (D.next.symm j))
  left_inv a := funext fun j => by simp
  right_inv b := funext fun j => by simp

theorem advance_apply (a : J → C) (i : J) :
    D.advance a i = D.link i (a (D.next i)) := rfl

theorem retreat_apply (a : J → C) (i : J) :
    D.advance.symm a (D.next i) = (D.link i).symm (a i) := by
  simp [advance]

variable [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

omit [Fintype J] [DecidableEq J] [Fintype C] in
theorem transport (a b : J → C) (i : J) :
    δ (D.advance a i) (D.advance b i) = δ (a (D.next i)) (b (D.next i)) := by
  simp [δ, advance_apply]

omit [Fintype J] [DecidableEq J] [Fintype C] in
theorem transfer_delta (a b : J → C) (i : J) :
    δ (D.advance a i) (b i) = δ (D.advance.symm b (D.next i)) (a (D.next i)) := by
  rw [← D.transport (D.advance.symm b) a, Equiv.apply_symm_apply, δ_symm]

/-- A staggered elementary transfer. -/
def row (u v : J → ℝ) : Matrix (J → C) (J → C) ℝ :=
  fun b a => ∏ i, (δ (a i) (b i) + u i) * (1 + q C * v i * δ (D.advance a i) (b i))

def T (r : ℝ) := D.row (fun _ => r) (fun _ => r)

omit [DecidableEq J] in
theorem plain_T (C : Type*) [Fintype C] [DecidableEq C] (s : Equiv.Perm J) (r : ℝ) :
    (plain C s).T r = Potts.T s r := rfl

theorem product_rows (u u' v v' : J → ℝ) (c a : J → C) :
    (D.row v' (u' ∘ D.next) * D.row u v) c a =
      ∏ i, pair (a i) (D.advance.symm c i) (c i) (D.advance a i)
        (u i) (u' i) (v i) (v' i) := by
  unfold pair
  rw [Matrix.mul_apply, Fintype.prod_sum]
  refine sum_congr rfl fun b _ => ?_
  unfold row leg
  simp only [prod_mul_distrib, Function.comp_apply]
  have shift : (∏ i, (1 + q C * u' (D.next i) * δ (D.advance b i) (c i))) =
      ∏ i, (1 + q C * u' i * δ (D.advance.symm c i) (b i)) := by
    rw [← Equiv.prod_comp D.next (fun i => 1 + q C * u' i * δ (D.advance.symm c i) (b i))]
    simp only [D.transfer_delta b c]
  rw [shift]
  have hv : (∏ i, (δ (b i) (c i) + v' i)) = ∏ i, (δ (c i) (b i) + v' i) :=
    prod_congr rfl fun i _ => by rw [δ_symm]
  rw [hv]
  ring

theorem exchange {u u' v v' : J → ℝ} {d : ℝ}
    (hd : 0 ≤ d) (hu : ∀ i, Step (q C) d (u i) (u' i))
    (hv : ∀ i, Step (q C) d (v i) (v' i)) :
    D.row v' (u' ∘ D.next) * D.row u v = D.row v (u ∘ D.next) * D.row u' v' := by
  ext c a
  rw [product_rows, product_rows]
  have hp : 0 < ∏ i, glue d (c i) (D.advance a i) := prod_pos fun _ _ => glue_pos hd _ _
  refine mul_left_cancel₀ hp.ne' ?_
  have hh : (∏ i, glue d (c i) (D.advance a i)) = ∏ i, glue d (a i) (D.advance.symm c i) := by
    rw [← Equiv.prod_comp D.next (fun i => glue d (a i) (D.advance.symm c i))]
    refine prod_congr rfl fun i _ => ?_
    rw [glue, glue, δ_symm, D.transfer_delta, δ_symm]
  conv_rhs => lhs; rw [hh]
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => switch_pair _ _ _ _ (hu i) (hv i)

private theorem T_swap {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    D.T t * D.T r = D.T r * D.T t := by
  have hq : 0 ≤ q C := Nat.cast_nonneg _
  have ht := hr.trans hrt
  have h : 0 < 1 + q C * r + q C * r * t := by positivity
  let d := (t - r) / (1 + q C * r + q C * r * t)
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hrt) h.le
  have he : Step (q C) d r t := by
    rw [Step, show d = _ from rfl, div_mul_cancel₀ _ h.ne']
    ring
  exact D.exchange (u := fun _ => r) (v := fun _ => r) (u' := fun _ => t)
    (v' := fun _ => t) hd (fun _ => he) (fun _ => he)

theorem T_commute {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    D.T t * D.T r = D.T r * D.T t := by
  rcases le_total r t with h | h
  · exact D.T_swap hr h
  · exact (D.T_swap ht h).symm

end Twist

end Quench.Potts
