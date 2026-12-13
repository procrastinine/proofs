module

public import Mbl.Localization.JordanWigner
public import Mbl.Localization.Assignment

/-!
# Nearest-neighbor exchange on an arbitrary finite path

Take a real matrix on the sites. Its diagonal terms multiply the local
occupation operators, while the off-diagonal terms move one occupation
between sites. If every hop is between neighbors, the Jordan–Wigner
strings cancel and this spin Hamiltonian is the fermionic lift.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Mbl.Memory Mbl.Memory.Ising
open scoped Matrix.Norms.L2Operator

namespace Spin

variable {I : Type*} [DecidableEq I] [Fintype I] {p : I → ℤ} {i j : I}
    {H A : Matrix I I ℝ}

/-- The ordinary spin lowering matrix. -/
def lower (i : I) : Operator I := ladder (fun _ => 0) i false

/-- The spin exchange Hamiltonian, with field convention Hᵢᵢ Nᵢ.
For a symmetric matrix each edge occurs in its two orientations. -/
def exchange (H : Matrix I I ℝ) : Operator I :=
  ∑ i, ∑ j, H i j • (star (lower i) * lower j)

theorem lower_mul (i : I) (A : Operator I) (x y : Bits I) :
    (lower i * A) x y = if x i = false then A (flip i x) y else 0 := by
  simp [lower, ladder_mul]

theorem raise_mul (i : I) (A : Operator I) (x y : Bits I) :
    (star (lower i) * A) x y = if x i = true then A (flip i x) y else 0 := by
  simp [lower, star_ladder, ladder_mul]

theorem onsite (p : I → ℤ) (i : I) :
    star (ladder p i false) * ladder p i false = star (lower i) * lower i := by
  simp only [lower, star_ladder]
  exact (ladder_diagonal p i true).trans (ladder_diagonal (fun _ => 0) i true).symm

theorem oriented_exchange (hp : Function.Injective p) (h : p j = p i + 1) :
    star (ladder p i false) * ladder p j false = star (lower i) * lower j := by
  ext x y
  simp only [lower, star_ladder, Bool.not_false, ladder_pair, parity_zero, one_mul]
  split
  · next he =>
    rw [parity_adjacent hp h, parity_flip_self, mark_flip,
      show mark x i = -1 by simp [mark, he.1], neg_neg, one_mul, parity_sq]
  · rfl

/-- Signed and ordinary spin exchanges agree for nearest neighbors. -/
theorem exchange_term (hp : Function.Injective p) (h : distance p i j ≤ 1) :
    star ((fermions hp).c i) * (fermions hp).c j = star (lower i) * lower j := by
  by_cases he : i = j
  · subst j
    exact onsite p i
  have hn := hp.ne he
  unfold distance at h
  rcases show p j = p i + 1 ∨ p i = p j + 1 by omega with hl | hl
  · exact oriented_exchange hp hl
  · have hs := congrArg star (oriented_exchange hp hl)
    simp only [star_mul, star_star] at hs
    exact hs

/-- Exact operator identity on the full spin Hilbert space. -/
theorem exchange_eq (hp : Function.Injective p) (h : PathMatrix p H) :
    exchange H = (fermions hp).lift H := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hz : H i j = 0
  · rw [hz, zero_smul, zero_smul]
  · rw [exchange_term hp (h i j hz)]

theorem exchange_hermitian (hp : Function.Injective p) (h : PathMatrix p H)
    (U : Modes H) : (exchange H).IsHermitian := by
  rw [exchange_eq hp h]
  exact (fermions hp).lift_selfAdjoint U

omit [Fintype I] in
/-- Arbitrary onsite fields preserve the path condition. -/
theorem path_diagonal (h : PathMatrix p A) (x : I → ℝ) : PathMatrix p (A + diagonal x) := by
  intro i j hij
  by_cases he : i = j
  · simp [he]
  · exact h i j (by simpa [he] using hij)

/-- One conserved spin for each site, after a single relabeling fixed by
the choice of one-particle modes. -/
def dressedSpin (hp : Function.Injective p) (U : Modes H) (i : I) : Operator I :=
  (fermions hp).integral U i

theorem dressedSpin_hermitian (hp : Function.Injective p) (U : Modes H) (i : I) :
    (dressedSpin hp U i).IsHermitian := (fermions hp).integral_selfAdjoint U i

theorem dressedSpin_sq (hp : Function.Injective p) (U : Modes H) (i : I) :
    dressedSpin hp U i * dressedSpin hp U i = 1 := (fermions hp).integral_sq U i

theorem dressedSpin_trace (hp : Function.Injective p) (U : Modes H) (i : I) :
    trace (dressedSpin hp U i) = 0 := ((fermions hp).localized U).charge_trace i

theorem dressedSpin_commute (hp : Function.Injective p) (U : Modes H) (i j : I) :
    Commute (dressedSpin hp U i) (dressedSpin hp U j) := (fermions hp).integral_commute U i j

theorem dressedSpin_conserved (hp : Function.Injective p) (h : PathMatrix p H)
    (U : Modes H) (i : I) : Commute (exchange H) (dressedSpin hp U i) := by
  rw [exchange_eq hp h]
  exact (fermions hp).integral_conserved U i

theorem dressedSpin_close (hp : Function.Injective p) (U : Modes H) (i : I)
    (h : U.leakage i < 1) :
    ‖siteZ i - dressedSpin hp U i‖ ≤ 2 * U.leakage i := by
  rw [← fermion_charge hp i]
  exact (fermions hp).integral_close U i h

end Spin

end Mbl.Localization
