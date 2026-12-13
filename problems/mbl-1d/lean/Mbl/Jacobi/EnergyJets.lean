module

public import Mbl.Jacobi.PointRows

/-!
# Direct responses as signed energy derivatives

Combine the resolvent identity with the differentiated eigenvalue
equations. Every expression in the deterministic detection theorem
is now an ordinary mixed derivative up to an explicit positive integer
factor.
-/

@[expose] public section
noncomputable section

open Matrix Finset

namespace Mbl.Jacobi.Modes

open Probability Probability.Jet Row

variable {n : ℕ} {A : Chain n} {d : Fin n → ℝ} {α R : Type*} [DecidableEq α]
    [CommRing R] [Algebra ℝ R] (S : Modes A) (P : Poles S.e d R)
    {C : α → Matrix (Fin n) (Fin n) ℝ}
    (p : Fin n → JetState (affine (A.matrix.map Complex.ofReal) (fun a => (C a).map Complex.ofReal)))
    {a b : α} {T : Finset α} {x y : Fin n} {k : ℕ}

lemma complex_hermitian (A : Chain n) : (A.matrix.map Complex.ofReal).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.map_apply,
    Complex.star_def, Complex.conj_ofReal, A.hermitian.isSymm.apply]

private lemma single_complex (i j : Fin n) :
    (Matrix.single i j (1 : ℝ)).map Complex.ofReal = Matrix.single i j 1 := by
  ext u v
  simp only [Matrix.map_apply, Matrix.single_apply]
  split <;> simp

private lemma energy_varied (hs : Function.Injective S.e) (he : ∀ i, (p i).energy ∅ = S.e i)
    (hC : ∀ i, ((C i).map Complex.ofReal).IsHermitian)
    (ha : a ∉ T) (hy : C a = Matrix.single y y 1)
    (hb : b ∈ T) (hx : ∀ l ∈ T, l ≠ b → C l = Matrix.single x x 1)
    (hk : (T.erase b).card = k+1)
    {W : Fin n → Row (Fin n) R} (h : Variation P.z A.matrix (C b) (S.rows P) W) :
    ∑ i, d i * (p i).energy (insert a T) =
      P.L (varyRow (S.rows P) W x y (k+1) (point y)) := by
  have hh := h.labelled (fun _ => rfl) hx y
  have ht := hh.energy P p (complex_hermitian A) hC hs he ha
    (by rw [hy, single_complex])
  rw [ht, labelled, ite_eq_left hb, hk]
  rfl

/-- One y derivative and k+1 repeated x derivatives. -/
theorem energy_repeated (hs : Function.Injective S.e) (he : ∀ i, (p i).energy ∅ = S.e i)
    (hC : ∀ i, ((C i).map Complex.ofReal).IsHermitian)
    (ha : a ∉ T) (hy : C a = Matrix.single y y 1)
    (hx : ∀ l ∈ T, C l = Matrix.single x x 1)
    (hk : T.card = k+1) :
    ∑ i, d i * (p i).energy (insert a T) =
      (Nat.factorial (k+1) : ℝ) * P.L ((S.full P).factor (site x) (site y) k) := by
  have hh := (S.variation P x x).labelled (a := a) (T := T) (C := C)
    (fun h => (ha h).elim) (fun l hl _ => hx l hl) y
  have ht := hh.energy P p (complex_hermitian A) hC hs he ha
    (by rw [hy, single_complex])
  rw [ht, labelled, ite_eq_right ha, hk, ← S.row_repeat P x y k]
  rfl

/-- A further derivative of a single site potential. -/
theorem energy_site (hs : Function.Injective S.e) (he : ∀ i, (p i).energy ∅ = S.e i)
    (hC : ∀ i, ((C i).map Complex.ofReal).IsHermitian)
    (ha : a ∉ T) (hy : C a = Matrix.single y y 1)
    (hb : b ∈ T) (hx : ∀ l ∈ T, l ≠ b → C l = Matrix.single x x 1)
    (hk : (T.erase b).card = k+1) {i : Fin n} (hi : C b = Matrix.single i i 1) :
    ∑ j, d j * (p j).energy (insert a T) =
      (Nat.factorial (k+1) : ℝ) * (S.full P).response P.L (site x) (site y) k (site i) (site i) := by
  rw [← S.row_varied P x y i i k]
  exact S.energy_varied P p hs he hC ha hy hb hx hk (by rw [hi]; exact S.variation P _ _)

/-- A further derivative of a hopping, varying both orientations. -/
theorem energy_bond (hs : Function.Injective S.e) (he : ∀ i, (p i).energy ∅ = S.e i)
    (hC : ∀ i, ((C i).map Complex.ofReal).IsHermitian)
    (ha : a ∉ T) (hy : C a = Matrix.single y y 1)
    (hb : b ∈ T) (hx : ∀ l ∈ T, l ≠ b → C l = Matrix.single x x 1)
    (hk : (T.erase b).card = k+1) {i j : Fin n}
    (hi : C b = Matrix.single i j 1 + Matrix.single j i 1) :
    ∑ l, d l * (p l).energy (insert a T) =
      (Nat.factorial (k+1) : ℝ) * 2 *
        (S.full P).response P.L (site x) (site y) k (site i) (site j) := by
  rw [← S.row_bond P x y i j k]
  exact S.energy_varied P p hs he hC ha hy hb hx hk (by
    rw [hi]; exact (S.variation P i j).add (S.variation P j i))

end Mbl.Jacobi.Modes
