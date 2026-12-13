module

public import Mbl.Heisenberg.Rotation.Runs

/-!
# The finite conjugation polynomial

If [S,D] = −X, conjugating D+X+L by the exponential of S has constant
part D+L after cancellation. The two series at positive order are the
commutators of L and X with coefficients 1/h! and h/(h+1)!.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

variable {Λ : Finset ℤ}

def bracket (S A : Op Λ) := S*A - A*S

def iterAd (S A : Op Λ) : ℕ → Op Λ
  | 0 => A
  | h+1 => bracket S (iterAd S A h)

def polynomial (S X L : Op Λ) (n : ℕ) : Op Λ :=
  L + ∑ k ∈ Finset.range n,
    (Tree.coeff false (k+1) • iterAd S L (k+1) +
     Tree.coeff true (k+1) • iterAd S X (k+1))

end Mbl.Heisenberg.Rotation
