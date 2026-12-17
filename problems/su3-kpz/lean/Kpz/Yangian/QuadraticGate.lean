import Kpz.Yangian.BlockExchange

/-!
# A quadratic coupling as a spectral gate

The square of the centred coupling is central. This allows a direct
exchange identity over complex rapidities, also at singular differences.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped BigOperators

namespace Kpz.Yangian

variable {N : ℕ} {G : LieAlg N}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma quadratic_exchange (Z L B : Mat ι) (h : Commute Z (L+B))
    (hs : Commute (Z*Z) L) (u v : ℂ) :
    ((u-v) • (1:Mat ι) + Complex.I • Z) *
        (u • L + v • B + (-Complex.I/2) • (Z*L-L*Z)) =
      (u • L + v • B - (-Complex.I/2) • (Z*L-L*Z)) *
        ((u-v) • 1 + Complex.I • Z) := by
  have hb : Z*B = L*Z+B*Z-Z*L := by
    have he := h.eq
    rw [mul_add,add_mul] at he
    exact eq_sub_of_add_eq' he
  have hk : Z*(Z*L) = L*(Z*Z) := by rw [← mul_assoc,hs.eq]
  simp only [mul_add,add_mul,mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,
    one_mul,mul_one,mul_assoc,hb,hk]
  module

theorem BlockExchange.quadratic {A B : Fin N → Mat ι} {Z : Mat ι}
    (hs : ∀ x, Commute (Z*Z) (A x))
    (ht : ∀ x, Commute Z (A x + B x))
    (hw : ∀ x, twist G A B x = (-Complex.I/2) • (Z*A x-A x*Z))
    (u v : ℂ) :
    BlockExchange G A (fun x => u • A x) B (fun x => v • B x)
      ((u-v) • (1:Mat ι) + Complex.I • Z) := by
  constructor
  · exact fun x => ((Commute.one_left _).smul_left _).add_left ((ht x).smul_left _)
  · intro x
    rw [hw]
    exact quadratic_exchange Z (A x) (B x) (ht x) (hs x) u v

end Kpz.Yangian
