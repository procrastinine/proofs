module

public import Mbl.Jacobi.Sylvester
public import Mbl.Jacobi.Matrix
public import Mbl.Jacobi.Response

/-!
# Principal restrictions and a rectangular commutator

Principal restrictions can overlap. A matrix supported in the product
of two restrictions obeys a Sylvester estimate using only entries of
its full commutator in that rectangle.
-/

@[expose] public section
noncomputable section

open Finset Matrix

namespace Mbl.Jacobi

variable {n : ℕ} {A : Chain n}

/-- Sites strictly to the left of a cut. -/
def below (n y : ℕ) := univ.filter fun i : Fin n => site i < y

/-- Sites strictly to the right of a cut. -/
def above (n x : ℕ) := univ.filter fun i : Fin n => x < site i

@[simp] lemma mem_below {y : ℕ} {i : Fin n} : i ∈ below n y ↔ site i < y := by simp [below]
@[simp] lemma mem_above {x : ℕ} {i : Fin n} : i ∈ above n x ↔ x < site i := by simp [above]

namespace Chain

/-- Principal matrix on any selected set of sites. -/
def window (A : Chain n) (s : Finset (Fin n)) : Matrix s s ℝ :=
  A.matrix.submatrix Subtype.val Subtype.val

lemma window_hermitian (A : Chain n) (s : Finset (Fin n)) : (A.window s).IsHermitian :=
  A.hermitian.submatrix _

def windowModes (A : Chain n) (s : Finset (Fin n)) := Localization.spectral (A.window_hermitian s)

lemma matrix_action (A : Chain n) (f : ℕ → ℝ) (i : Fin n) :
    (A.matrix *ᵥ (fun j => f (site j))) i = A.action f (site i) := by
  have he (k : ℕ) (h : 1 ≤ k) (hn : k ≤ n) :
      extend (fun j : Fin n => f (site j)) k = f k := by
    obtain ⟨j,rfl⟩ := exists_site h hn
    rw [extend_site]
  have hh : A.t i.val * extend (fun j : Fin n => f (site j)) i.val = A.t i.val * f i.val := by
    by_cases hz : i.val = 0
    · rw [hz, A.left, zero_mul, zero_mul]
    · rw [he _ (by omega) i.isLt.le]
  have hh' : A.t (site i) * extend (fun j : Fin n => f (site j)) (site i + 1) =
      A.t (site i) * f (site i + 1) := by
    rcases (site_mem i).2.eq_or_lt with hn | hn
    · rw [hn, A.right, zero_mul, zero_mul]
    · rw [he _ (by omega) hn]
  rw [A.matrix_mulVec, hh, hh', action, show site i - 1 = i.val from Nat.add_sub_cancel ..]

lemma window_action (A : Chain n) {s : Finset (Fin n)} (f : ℕ → ℝ)
    (hf : ∀ j : Fin n, j ∉ s → f (site j) = 0) (i : s) :
    (A.window s *ᵥ (fun j : s => f (site j.val))) i = A.action f (site i.val) := by
  rw [← A.matrix_action, mulVec, dotProduct, mulVec, dotProduct]
  change ∑ j : s, A.matrix i.val j.val * f (site j.val) = _
  rw [← Finset.sum_subtype s (fun _ => Iff.rfl) (fun j => A.matrix i.val j * f (site j))]
  exact sum_subset (subset_univ _) fun j _ hj => by rw [hf j hj, mul_zero]

/-- A gap bound for principal restrictions in site coordinates. -/
def WindowGap (A : Chain n) (s t : Finset (Fin n)) (H : ℝ) :=
  CrossGap (A.windowModes s) (A.windowModes t) H

lemma window_sylvester {s t : Finset (Fin n)} {H b : ℝ}
    (h : A.WindowGap s t H) (hH : 0 ≤ H) (hb : 0 ≤ b) {M : ℕ → ℕ → ℝ}
    (hs : ∀ i : Fin n, i ∉ s → ∀ j, M (site i) j = 0)
    (ht : ∀ j : Fin n, j ∉ t → ∀ i, M i (site j) = 0)
    (hm : ∀ i ∈ s, ∀ j ∈ t, |A.commutator M (site i) (site j)| ≤ b)
    {i j : Fin n} (hi : i ∈ s) (hj : j ∈ t) : |M (site i) (site j)| ≤ H * n * b := by
  let X : Matrix s t ℝ := Matrix.of fun i j => M (site i.val) (site j.val)
  have hc (u : Finset (Fin n)) : Fintype.card u ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
      (fun x : u => x.val) Subtype.val_injective
  refine Sylvester.entry h hH hb (hc s) (hc t) (X := X) ?_ ⟨i,hi⟩ ⟨j,hj⟩
  intro i j
  have ha : (A.window s * X) i j = A.action (fun l => M l (site j.val)) (site i.val) :=
    A.window_action (fun l => M l (site j.val)) (fun l hl => hs l hl _) i
  have hh : (X * A.window t) i j = A.action (M (site i.val)) (site j.val) := by
    rw [← A.window_action _ (fun l hl => ht l hl _) j, Matrix.mul_apply, mulVec, dotProduct]
    refine sum_congr rfl fun k _ => ?_
    have he := (A.window_hermitian t).apply j k
    rw [star_trivial] at he
    rw [he, mul_comm]
    rfl
  rw [Matrix.sub_apply, ha, hh]
  exact hm _ i.property _ j.property

end Chain

end Mbl.Jacobi
