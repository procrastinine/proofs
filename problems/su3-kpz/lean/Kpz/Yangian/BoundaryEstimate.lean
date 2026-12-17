import Kpz.Yangian.BoundaryProbe

/-!
# A quantitative test for leakage through the left endpoint

An interval and its one-site translate detect any nonzero part of
the leakage acting on the second site. Each distant spin yields a
separate orthogonal copy, hence a lower bound linear in the volume
for the squared norm of the original derivative.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.Setting Kpz.Rows Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian

section Sum

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

lemma readings_le (X : α → Matrix ι ι ℂ) (Y : Matrix ι ι ℂ)
    (ho : ∀ i j, i ≠ j → ntr ((X i)ᴴ * X j) = 0)
    (he : ∀ i, ntr ((X i)ᴴ * Y) = ntr ((X i)ᴴ * X i)) :
    ∑ i, ms (X i) ≤ ms Y := by
  have hh := ms_nonneg ((∑ i, X i) - Y)
  rw [ms_sub, ms_sum _ X (fun i _ j _ => ho i j), conjTranspose_sum, Finset.sum_mul,
    ntr_sum, Complex.re_sum] at hh
  simp only [he] at hh
  change 0 ≤ (∑ i, ms (X i)) + ms Y - 2 * ∑ i, ms (X i) at hh
  linarith

end Sum

variable {N d n : ℕ} [NeZero d] {G : LieAlg N}
    {V : Rep G (Fin d)} {η : Bond d} {h : Two d}

/-- The part of X which has zero partial trace over the second site. -/
def secondPart (X : Two d) : Two d := X - trR X ⊗ₖ 1

lemma secondPart_zero (X : Two d) : trR (secondPart X) = 0 := by
  rw [secondPart, trR_sub, trR_kron_one, sub_self]

lemma secondPart_pair (X : Two d) :
    ntr ((secondPart X)ᴴ * X) = ntr ((secondPart X)ᴴ * secondPart X) := by
  have he : ntr ((secondPart X)ᴴ * (trR X ⊗ₖ (1 : One d))) = 0 := by
    rw [← Kpz.LaxChain.ntr_trR, trR_mul_kron, trR_conjTranspose, secondPart_zero,
      conjTranspose_zero, zero_mul, ntr_zero]
  conv_rhs => rhs; rhs; rw [secondPart]
  rw [mul_sub, ntr_sub, he, sub_zero]

def bulkSite (i : Fin n) : Fin (n+3+2) := ⟨i.val + 3, by omega⟩

lemma bulkSite_interior (i : Fin n) : Interior (bulkSite i) := by
  unfold Interior bulkSite
  simp only
  omega

lemma bulkSite_injective : Function.Injective (bulkSite (n := n)) := by
  intro i j h
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

lemma sample_ms (P : Two d) (b : Fin N) (i : Fin n) :
    ms (sample P (V.T b) (bulkSite i)) = ms P * V.cT := by
  have he := (bulkSite_interior i).hit P P (V.T b) (V.T b)
  rw [reading_apply, ← sample, V.herm, V.trace_orth b b, ite_eq_left rfl] at he
  rw [ms, he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rfl

/-- Every direction gives a finite-size lower bound, with no symmetry
hypothesis. There are n+4 sites in the original interval. -/
theorem left_lower (he : η.h = toCfg h) (A : One d) (b : Fin N) (n : ℕ) :
    n * (ms (secondPart (leak h (adM (V.T b) A))) * V.cT / 4) ≤
    size V η A (n+4) := by
  let X := leak h (adM (V.T b) A)
  let P := secondPart X
  let F := fun i : Fin n => sample P (V.T b) (bulkSite i)
  have ho (i j : Fin n) (hij : i ≠ j) : ntr ((F i)ᴴ * F j) = 0 :=
    (bulkSite_interior i).cross P P (V.ntr_T b) (bulkSite_injective.ne hij.symm) _
  have hp (i : Fin n) :
      ntr ((F i)ᴴ * shifted V η A (n+3)) = ntr ((F i)ᴴ * F i) := by
    have hs := bulkSite_interior i
    change reading P (V.T b) (bulkSite i) (shifted V η A (n+3)) =
      reading P (V.T b) (bulkSite i) (place 0 P * loc (bulkSite i) (V.T b))
    rw [hs.detect (secondPart_zero X) he, hs.hit, V.herm, V.trace_orth b b,
      ite_eq_left rfl, secondPart_pair]
  have hsum := (readings_le F _ ho hp).trans (ms_shifted V η A (n+3))
  simp only [F, sample_ms, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  change n * (ms P * V.cT / 4) ≤ _
  linarith

theorem Small.left_leak {A : One d} (hs : Small (size V η A)) (he : η.h = toCfg h)
    (hV : 0 < V.cT) (b : Fin N) : secondPart (leak h (adM (V.T b) A)) = 0 := by
  have hz := hs.coeff_zero 4
    (div_nonneg (mul_nonneg (ms_nonneg _) hV.le) (by norm_num)) (left_lower he A b)
  exact ms_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right
    (by norm_num))).resolve_right hV.ne')

end Kpz.Yangian
