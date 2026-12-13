module

public import Mbl.LateTime.Commutator

/-!
# Zero diagonals from symmetries

A simple energy level has zero expectation of any observable odd
under an invertible symmetry. The same assertion holds for a symmetry
that includes transposition, so an arbitrary complex eigenbasis may
be used for a real Hamiltonian.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Mbl.LateTime

open Memory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H U A B R S G : Matrix ι ι ℂ} {E : ι → ℝ}

private lemma diagonal_of_commute (h : Function.Injective E)
    (hc : realDiag E * G = G * realDiag E) (i j : ι) (hij : i ≠ j) : G i j = 0 := by
  have hh := congrArg (fun M : Matrix ι ι ℂ => M i j) hc
  change (realDiag E * G) i j = (G * realDiag E) i j at hh
  rw [realDiag, diagonal_mul, mul_diagonal, mul_comm (G i j),
    ← sub_eq_zero, ← sub_mul, ← Complex.ofReal_sub] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast sub_ne_zero.mpr (h.ne hij))

private lemma diagonal_zero (h : Function.Injective E)
    (hc : realDiag E * G = G * realDiag E) (hg : ∃ S, G * S = 1)
    (ha : B * G = -(G * A)) (he : ∀ i, B i i = A i i) (i : ι) : A i i = 0 := by
  have hl (X : Matrix ι ι ℂ) : (G * X) i i = G i i * X i i := by
    rw [Matrix.mul_apply, sum_eq_single_of_mem i (mem_univ _)]
    exact fun j _ hj => by rw [diagonal_of_commute h hc i j hj.symm, zero_mul]
  have hr (X : Matrix ι ι ℂ) : (X * G) i i = X i i * G i i := by
    rw [Matrix.mul_apply, sum_eq_single_of_mem i (mem_univ _)]
    exact fun j _ hj => by rw [diagonal_of_commute h hc j i hj, mul_zero]
  obtain ⟨S,hs⟩ := hg
  have hn := hl S
  rw [hs, Matrix.one_apply_eq] at hn
  have hh := hr B
  rw [ha, Matrix.neg_apply, hl, he, mul_comm _ (G i i)] at hh
  exact (mul_eq_zero.mp (neg_eq_self.mp hh)).resolve_left
    (fun hz => by rw [hz, zero_mul] at hn; exact one_ne_zero hn)

/-- Invertible linear symmetries that commute with the Hamiltonian. -/
theorem odd_diagonal (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (h : Function.Injective E) (hs : R * S = 1) (hc : H * R = R * H)
    (ha : A * R = -(R * A)) (i : ι) : coords U A i i = 0 := by
  refine diagonal_zero (G := coords U R) (B := coords U A) h ?_ ⟨coords U S,?_⟩ ?_ (fun _ => rfl) i
  · rw [← hE, ← coords_mul hU, ← coords_mul hU, hc]
  · rw [← coords_mul hU, hs, coords_one hU]
  · rw [← coords_mul hU, ← coords_mul hU, ha]
    simp only [coords, Matrix.mul_neg, Matrix.neg_mul]

/-- A symmetry represented by transposition and an invertible change
of basis. Ordinary transposition is the special case R = 1. -/
theorem transpose_odd_diagonal (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (h : Function.Injective E) (hs : R * S = 1) (hc : Hᵀ * R = R * H)
    (ha : Aᵀ * R = -(R * A)) (i : ι) : coords U A i i = 0 := by
  let G := Uᵀ * R * U
  have hl (X : Matrix ι ι ℂ) : G * coords U X = Uᵀ * (R * X) * U := by
    unfold G coords
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U (star U), (Unitary.mem_iff.mp hU).2, one_mul]
  have hr (X : Matrix ι ι ℂ) : (coords U X)ᵀ * G = Uᵀ * (Xᵀ * R) * U := by
    unfold G coords
    simp only [transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U)ᵀ Uᵀ, ← transpose_mul,
      (Unitary.mem_iff.mp hU).2, transpose_one, one_mul]
  have he : (coords U H)ᵀ = realDiag E := by rw [hE,realDiag,diagonal_transpose]
  refine diagonal_zero (G := G) (A := coords U A) (B := (coords U A)ᵀ) h ?_
    ⟨star U * S * (star U)ᵀ,?_⟩ ?_ (fun _ => rfl) i
  · have hh := hr H
    rw [he, hc, ← hl H, hE] at hh
    exact hh
  · unfold G
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U (star U), (Unitary.mem_iff.mp hU).2, one_mul,
      ← Matrix.mul_assoc R S, hs, one_mul, ← transpose_mul, (Unitary.mem_iff.mp hU).1, transpose_one]
  · rw [hl, hr, ha, Matrix.mul_neg, Matrix.neg_mul]

theorem skew_diagonal (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (h : Function.Injective E) (hh : H.IsSymm) (ha : Aᵀ = -A) (i : ι) :
    coords U A i i = 0 :=
  transpose_odd_diagonal hU hE h (R := 1) (S := 1) (one_mul _)
    (by rw [one_mul,mul_one,hh.eq]) (by rw [one_mul,mul_one,ha]) i

theorem skew_commutator_two (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (h : Nonresonant E) (hh : H.IsSymm)
    (hA : A.IsHermitian) (ha : A * A = 1) (hat : Aᵀ = -A)
    (hB : B.IsHermitian) (hb : B * B = 1) (hbt : Bᵀ = -B) :
    HasMean (commutatorSquare H A B) (1 + 1) :=
  commutator_two hU hE h hA ha hB hb
    (skew_diagonal hU hE h.injective hh hat) (skew_diagonal hU hE h.injective hh hbt)

end Mbl.LateTime
