import Kpz.YangianCorrected.FiniteTest
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Four real samples per active correction

By interpolation we can allow arbitrary independent real multiples of the
local corrections after testing only the coefficients `-1, 0, 1, 2` on the
small subfamilies selected by the finite test.
-/

noncomputable section
namespace Kpz.Yangian.Corrected

open Axis Finset
attribute [local instance 100] LieRing.ofAssociativeRing

section Scalars

variable {ι A : Type*} [Ring A] {R : Type*} [CommSemiring R] [Algebra R A] {q p j l : Triple A}

theorem comm_smul (a : R) (x y : A) : ⁅x, a • y⁆ = a • ⁅x,y⁆ := by
  rw [Ring.lie_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

theorem smul_commutator (a : R) (x y : A) : ⁅a • x, y⁆ = a • ⁅x,y⁆ := by
  rw [Ring.lie_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

theorem Covariant.smul (u : Covariant q j) (a : R) : Covariant q (a • j) := by
  constructor <;> simp only [Pi.smul_apply, comm_smul, u.ee, u.ef, u.eh, u.fe, u.ff, u.fh, u.he, u.hf, u.hh,
    smul_zero, smul_neg, mul_smul_comm]

theorem Apart.smul (a : Apart q p) (t : R) : Apart q (t • p) :=
  fun i k => by rw [Pi.smul_apply, comm_smul, a _ _, smul_zero]

end Scalars

variable {ι A : Type*} [Ring A] [Algebra ℝ A]

def Sample (t : ℝ) : Prop := t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2

theorem cubic_interpolation (F : ℝ → A) (x y z w : A)
    (hf : ∀ t : ℝ, F t = x + t • y + t^2 • z + t^3 • w)
    (h : ∀ t : ℝ, Sample t → F t = 0) (t : ℝ) : F t = 0 := by
  have he : (6:ℝ) • F t = (t*(1-t)*(t-2)) • F (-1) + (3*(t+1)*(t-1)*(t-2)) • F 0 +
      (3*(t+1)*t*(2-t)) • F 1 + ((t+1)*t*(t-1)) • F 2 := by
    simp only [hf]
    module
  rw [h (-1) (.inl rfl), h 0 (.inr (.inl rfl)), h 1 (.inr (.inr (.inl rfl))),
    h 2 (.inr (.inr (.inr rfl))), smul_zero, smul_zero, smul_zero, smul_zero,
    zero_add, zero_add, zero_add] at he
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

theorem residual_interpolation (q x y : Triple A)
    (hs : ∀ t : ℝ, Sample t → residual q (x+t • y) = 0) (t : ℝ) :
    residual q (x+t • y) = 0 := by
  let M := ⁅x e,y f⁆ + ⁅y e,x f⁆
  refine cubic_interpolation (fun a => residual q (x+a • y)) (residual q x)
    (⁅M,x h⁆ + ⁅⁅x e,x f⁆,y h⁆ - 4 * ((q f * y e - y f * q e) * q h))
    (⁅M,y h⁆ + ⁅⁅y e,y f⁆,x h⁆) ⁅⁅y e,y f⁆,y h⁆ ?_ hs t
  intro a
  simp only [M, residual, Pi.add_apply, Pi.smul_apply, add_lie, lie_add, comm_smul,
    smul_commutator, add_mul, mul_add, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc]
  module

theorem residual_samples (q x : Triple A) (u : ι → Triple A) (s : Finset ι)
    (h : ∀ c : ι → ℝ, (∀ i ∈ s, Sample (c i)) →
      residual q (x + ∑ i ∈ s, c i • u i) = 0) (c : ι → ℝ) :
    residual q (x + ∑ i ∈ s, c i • u i) = 0 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => exact h c (by simp)
  | @insert i s hi ih =>
    rw [sum_insert hi, add_comm (c i • _), ← add_assoc]
    refine residual_interpolation _ _ _ ?_ _
    intro a ha
    rw [add_right_comm]
    apply ih
    intro b hb
    have h' : ∀ j ∈ insert i s, Sample (Function.update b i a j) := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa using ha
      · simpa [Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj))] using hb j hj
    have he : (∑ j ∈ s, Function.update b i a j • u j) = ∑ j ∈ s, b j • u j := by
      exact sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj))]
    have ht := h _ h'
    rwa [sum_insert hi, Function.update_self, he, ← add_assoc] at ht

namespace Chain

variable (C : Chain ι A) {m n r : ℕ} {s : Finset ι}

/-- Each occurrence of a local vector operator receives its own coefficient. -/
def vary {R : Type*} [CommSemiring R] [Algebra R A] (c : ι → R) : Chain ι A where
  site := C.site
  term i := c i • C.term i
  lo := C.lo
  hi := C.hi
  support := C.support
  spin := C.spin
  separate := C.separate
  local_site i x h := ((C.local_site i x h).symm.smul _).symm
  local_term i j h := (((C.local_term i j h).smul _).symm.smul _).symm
  vector i := (C.vector i).smul _

theorem passes_vary (c : ι → ℝ) :
    (C.vary c).Passes m n s ↔
      residual (total C.site m n) (ordered C.site m n + ∑ i ∈ s, c i • C.term i) = 0 :=
  Iff.rfl

/-- On each tested interval at most three independently chosen coefficients
are needed. The conclusion allows arbitrary real values simultaneously. -/
theorem samples (hmn : m ≤ n) (hs : C.Inside m n s) (hw : ∀ i ∈ s, C.hi i - C.lo i ≤ r)
    (ht : ∀ a b, m ≤ a → a ≤ b → b ≤ n → b-a ≤ 3*(r-1)+1 →
      ∀ t ⊆ s, C.Inside a b t → t.card ≤ 3 → C.Covers a b t →
      ∀ c : ι → ℝ, (∀ i ∈ t, Sample (c i)) → (C.vary c).Passes a b t)
    (c : ι → ℝ) : (C.vary c).Passes m n s := by
  apply (C.vary c).of_sparse hmn hs
  intro a b hma hab hbn t hts hi hcard hc
  have hlen := (C.width_of_cover hc (fun i h => hw i (hts h))).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcard) 1)
  rw [passes_vary]
  apply residual_samples (total C.site a b) (ordered C.site a b) C.term t _ c
  exact fun b' hb' => (C.passes_vary b').mp (ht a b hma hab hbn hlen t hts hi hcard hc b' hb')

end Chain


end Kpz.Yangian.Corrected


