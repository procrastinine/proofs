import Kpz.YangianEnergy.Insertion

/-!
# A local representative of an insertion

First propagate the logarithmic derivative at a single gate through
n more gates by conjugation. Finally swap the auxiliary space with
one unused site. This leaves an operator supported on n+2 physical
sites, skew-adjoint for real rapidities.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast
open scoped Matrix.Norms.Operator ContDiff

namespace Kpz.Yangian

namespace Periodic

variable {d L : ℕ} [NeZero L]

/-- A local observable commutes with everything acting trivially on its support. -/
def Local (i : Fin L) (r : ℕ) (M : ChainOp d L) : Prop :=
  ∀ X : ChainOp d L, (∀ j ∈ segment i r, ∀ A : One d, Commute X (loc j A)) → Commute X M

lemma Local.away {i j : Fin L} {r : ℕ} {M : ChainOp d L} (h : Local i r M)
    (hj : j ∉ segment i r) (A : One d) : Commute (loc j A) M :=
  h _ fun k hk B => loc_comm (by rintro rfl; exact hj hk) A B

omit [NeZero L] in
lemma commute_ptr {X : ChainOp d L} {M : register d L}
    (h : Commute (siteHom (Fin d) (Cfg d L) X) M) : Commute X (ptrA M) := by
  have e := congrArg ptrA h.eq
  rwa [ptrA_siteHom_mul, ptrA_mul_siteHom] at e

lemma smooth_diff {ι : Type*} [Fintype ι] {f : ℝ → Mat ι} (h : Smooth f) (u : ℝ) :
    HasDerivAt f (deriv f u) u :=
  ((h.differentiable (by simp)) u).hasDerivAt

end Periodic

namespace RationalSquare

open Periodic

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V)

variable [NeZero L]

/-- The gate at a physical site, with an additional register shared by the row. -/
def placed (i : Fin L) (u : ℝ) : register d L := thA i (Q.R u)

omit [NeZero L] in
lemma placed_star (i : Fin L) (u : ℝ) :
    (Q.placed i u)ᴴ = thA i (Q.R u)ᴴ := (thA_conjTranspose _ _).symm

omit [NeZero L] in
lemma smooth_placed (i : Fin L) : Smooth (Q.placed i) := smooth_thA i Q.smooth_R

omit [NeZero L] in
lemma placed_zero (i : Fin L) : Q.placed i 0 = exchangeAt i := by
  rw [placed, Q.regular, exchangeAt]

/-- Conjugate the logarithmic derivative through the next n sites. -/
def moved (i : Fin L) : ℕ → ℝ → register d L
  | 0 => fun u => thA i (deriv Q.R u * (Q.R u)ᴴ)
  | n+1 => fun u =>
    Q.placed (i + ((n+1 : ℕ) : Fin L)) u * moved i n u *
      (Q.placed (i + ((n+1 : ℕ) : Fin L)) u)ᴴ

lemma moved_zero (i : Fin L) (u : ℝ) :
    Q.moved i 0 u = thA i (deriv Q.R u * (Q.R u)ᴴ) := rfl

lemma moved_succ (i : Fin L) (n : ℕ) (u : ℝ) :
    Q.moved i (n+1) u =
      Q.placed (i + ((n+1 : ℕ) : Fin L)) u * Q.moved i n u *
        (Q.placed (i + ((n+1 : ℕ) : Fin L)) u)ᴴ := rfl

def density (i : Fin L) (n : ℕ) (u : ℝ) : ChainOp d L :=
  let P : register d L := exchangeAt (i + ((n+1 : ℕ) : Fin L))
  ptrA (P * Q.moved i n u * P)

lemma smooth_moved (i : Fin L) (n : ℕ) : Smooth (Q.moved i n) := by
  induction n with
  | zero =>
    rw [moved]
    exact smooth_thA i ((smooth_deriv Q.smooth_R).mul (smooth_star Q.smooth_R))
  | succ n ih =>
    rw [moved]
    exact ((Q.smooth_placed _).mul ih).mul (smooth_star (Q.smooth_placed _))

lemma smooth_density (i : Fin L) (n : ℕ) : Smooth (Q.density i n) :=
  smooth_ptr ((contDiff_const.mul (Q.smooth_moved i n)).mul contDiff_const)

lemma comm_moved (i : Fin L) (n : ℕ) (u : ℝ) (X : ChainOp d L)
    (hx : ∀ j ∈ segment i (n+1), ∀ A : One d, Commute X (loc j A)) :
    Commute (siteHom (Fin d) (Cfg d L) X) (Q.moved i n u) := by
  induction n with
  | zero =>
    rw [moved]
    exact commute_siteHom_thA (fun a b => (hx i (by simp [segment_end]) _).eq) _
  | succ n ih =>
    rw [segment_end] at hx
    rw [Q.moved_succ, Q.placed_star]
    have ht (M : Two d) : Commute (siteHom (Fin d) (Cfg d L) X)
        (thA (i + ((n+1 : ℕ) : Fin L)) M) :=
      commute_siteHom_thA (fun a b => (hx _ List.mem_cons_self _).eq) _
    exact ((ht _).mul_right (ih fun j hj => hx j (List.mem_cons_of_mem _ hj))).mul_right (ht _)

theorem local_density (i : Fin L) (n : ℕ) (u : ℝ) : Local i (n+2) (Q.density i n u) := by
  intro X hx
  rw [segment_end] at hx
  have ht : Commute (siteHom (Fin d) (Cfg d L) X)
      (exchangeAt (i + ((n+1 : ℕ) : Fin L))) :=
    commute_siteHom_thA (fun a b => (hx _ List.mem_cons_self _).eq) _
  have hs := Q.comm_moved i n u X fun j hj => hx j (List.mem_cons_of_mem _ hj)
  exact commute_ptr ((ht.mul_right hs).mul_right ht)

variable [NeZero d]

lemma pure_density (i : Fin L) {n : ℕ} (hn : n+2 ≤ L) (u : ℝ) :
    siteHom (Fin d) (Cfg d L) (Q.density i n u) =
      exchangeAt (i + ((n+1 : ℕ) : Fin L)) * Q.moved i n u *
        exchangeAt (i + ((n+1 : ℕ) : Fin L)) := by
  apply exchangeAt_physical
  intro A
  apply Q.comm_moved
  exact fun j hj B => loc_comm (by rintro rfl; exact last_fresh i (show n+1 < L by omega) hj) A B

omit [NeZero L] in
lemma placed_unitary (i : Fin L) (u : ℝ) : (Q.placed i u)ᴴ * Q.placed i u = 1 ∧
    Q.placed i u * (Q.placed i u)ᴴ = 1 := by
  rw [Q.placed_star, placed, ← map_mul, ← map_mul]
  exact ⟨by rw [show (Q.R u)ᴴ * Q.R u = 1 from (Q.labels.unitary u).1, map_one],
    by rw [show Q.R u * (Q.R u)ᴴ = 1 from (Q.labels.unitary u).2, map_one]⟩

omit [NeZero L] in
lemma core_skew (u : ℝ) : (deriv Q.R u * (Q.R u)ᴴ)ᴴ = -(deriv Q.R u * (Q.R u)ᴴ) := by
  have h := ((smooth_diff Q.smooth_R u).fun_mul (smooth_diff (smooth_star Q.smooth_R) u)).deriv
  have hd := iterated_star Q.smooth_R 1 u
  rw [iteratedDeriv_one, iteratedDeriv_one] at hd
  rw [show (fun t => Q.R t * (Q.R t)ᴴ) = fun _ => 1 from
      funext fun t => (Q.labels.unitary t).2, deriv_const] at h
  erw [hd] at h
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h.symm)

lemma moved_skew (i : Fin L) (n : ℕ) (u : ℝ) : (Q.moved i n u)ᴴ = -Q.moved i n u := by
  induction n with
  | zero => rw [moved, ← thA_conjTranspose, Q.core_skew, map_neg]
  | succ n ih =>
    rw [Q.moved_succ, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ih,
      neg_mul, mul_neg, mul_assoc]

theorem density_skew (i : Fin L) (n : ℕ) (u : ℝ) :
    (Q.density i n u)ᴴ = -Q.density i n u := by
  unfold density
  dsimp only
  rw [ptrA_conjTranspose, conjTranspose_mul, conjTranspose_mul, exchangeAt_star,
    Q.moved_skew, neg_mul, mul_neg, ← mul_assoc]
  exact map_neg ptrAL _

end RationalSquare

end Kpz.Yangian
