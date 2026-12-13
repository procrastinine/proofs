module

public import Quench.Potts.Twist.Trace
public import Quench.FK.Twist

/-!
# A diagonal torus with both colour identifications specified

In a trace of elementary transfers, time follows the row index to the
column index. The top row is read through the time permutation. For a
diagonal bond a spatial permutation is applied after the time
permutation. The identity below allows both of these to be present.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Twist

open Matrix FK

namespace Torus

variable {J C : Type*} {n : ℕ}

abbrev Vertex (n : ℕ) (J : Type*) := Fin n × J
abbrev Edge (n : ℕ) (J : Type*) := Fin n × J × Bool

def ends (s : Equiv.Perm J) : Edge n J → Vertex n J × Vertex n J
  | (i,j,true) => ((i,j), (finRotate n i,j))
  | (i,j,false) => ((i,j), (finRotate n i,s j))

def transport (D : Twist J C) (h : Equiv.Perm C) : Edge n J → Equiv.Perm C
  | (i,_,true) => (ring n h).link i
  | (i,j,false) => D.link j * (ring n h).link i

variable [Fintype C] [Nonempty C]

def odds (C : Type*) [Fintype C] (r : ℝ) : Edge n J → ℝ
  | (_,_,true) => r⁻¹
  | (_,_,false) => q C * r

def model (C : Type*) [Fintype C] [Nonempty C] (s : Equiv.Perm J) (n : ℕ)
    {r : ℝ} (hr : 0 < r) : Model (Vertex n J) (Edge n J) where
  q := q C
  one_le := by unfold q; exact_mod_cast Fintype.card_pos
  ends := ends s
  odds := odds C r
  nonneg := by
    rintro ⟨i,j,b⟩
    cases b
    · exact mul_nonneg (Nat.cast_nonneg _) hr.le
    · exact inv_nonneg.mpr hr.le

variable [Fintype J] [DecidableEq J] [DecidableEq C]
  (D : Twist J C) (h : Equiv.Perm C) {r : ℝ}

omit [Fintype C] [Nonempty C] [DecidableEq C] [Fintype J] [DecidableEq J] in
theorem time_apply (x : Fin n → J → C) (i : Fin n) (j : J) :
    (ring n (global J h)).advance x i j = (ring n h).link i (x (finRotate n i) j) := by
  by_cases hi : wrap i
  · simp [advance_apply, ring, hi, global_apply]
  simp [advance_apply, ring, hi]

omit [Nonempty C] [DecidableEq J] in
theorem step (hr : 0 < r) (x : Fin n → J → C) (i : Fin n) :
    D.T r (x i) ((ring n (global J h)).advance x i) =
      ∏ j, r * ∏ b, (1 + odds C r (i,j,b) *
        δ (Function.uncurry x (ends D.next (i,j,b)).1)
          (transport D h (i,j,b) • Function.uncurry x (ends D.next (i,j,b)).2)) := by
  refine prod_congr rfl fun j _ => ?_
  rw [Fintype.prod_bool]
  simp only [odds, ends, transport, Function.uncurry, Equiv.Perm.smul_def,
    Equiv.Perm.mul_apply, D.advance_apply, time_apply]
  rw [δ_symm (x i j), δ_symm (x i j), ← mul_assoc r, mul_add r, mul_one, ← mul_assoc,
    mul_inv_cancel₀ hr.ne', one_mul, add_comm r]

omit [DecidableEq J] in
theorem weights (hr : 0 < r) (x : Fin n → J → C) :
    (∏ i, D.T r (x i) ((ring n (global J h)).advance x i)) =
      (r ^ Fintype.card J)^n *
        (model C D.next n hr).twistWeight (transport D h) univ (Function.uncurry x) := by
  simp only [step D h hr, Model.twistWeight, Fintype.prod_prod_type, prod_mul_distrib,
    prod_const, card_univ, Fintype.card_fin]
  rfl

theorem trace_eq (n : ℕ) [NeZero n] (hr : 0 < r) (f : (J → C) → ℝ) :
    trace (relabel J h * diagonal f * (D.T r)^n) =
      (r ^ Fintype.card J)^n * (model C D.next n hr).twistTotal
        (transport D h) univ (fun c => f (fun j => c (0,j))) := by
  rw [temporal, Model.twistTotal, mul_sum]
  exact Fintype.sum_equiv (Equiv.curry (Fin n) J C).symm _ _
    (fun x => by rw [weights D h hr, mul_assoc]; rfl)

theorem trace_unmarked (n : ℕ) [NeZero n] (hr : 0 < r) :
    trace (relabel J h * (D.T r)^n) =
      (r ^ Fintype.card J)^n * (model C D.next n hr).twistTotal
        (transport D h) univ (fun _ : Vertex n J → C => 1) := by
  simpa using trace_eq D h n hr (fun _ => 1)

theorem trace_plain (C : Type*) [Fintype C] [Nonempty C] [DecidableEq C]
    (s : Equiv.Perm J) (n : ℕ) [NeZero n] (hr : 0 < r) :
    trace ((Potts.T (C := C) s r)^n) =
      (r ^ Fintype.card J)^n * (model C s n hr).Z ⊥ univ := by
  have hp : transport (plain C s) 1 = (1 : Edge n J → Equiv.Perm C) := by
    funext e
    rcases e with ⟨i,j,b⟩
    cases b <;> simp [transport, plain, ring]
  have he := trace_unmarked (plain C s) 1 n hr
  rw [relabel_one, one_mul, plain_T, hp] at he
  rw [he, ← Model.spin_partition (model C s n hr) ⊥ univ (C := C) rfl]
  simp only [Model.spinTotal, colour_eq_bot, Model.twistTotal, Model.spinWeight,
    Model.twistWeight, Pi.one_apply, one_smul]
  rfl

theorem trace_le (n : ℕ) [NeZero n] (hr : 0 < r) :
    trace (relabel J h * (D.T r)^n) ≤ trace ((Potts.T (C := C) D.next r)^n) := by
  rw [trace_unmarked D h n hr, trace_plain C D.next n hr]
  exact mul_le_mul_of_nonneg_left (Model.twist_le _ _ _ rfl) (by positivity)

end Torus

end Quench.Potts.Twist
