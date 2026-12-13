module

public import Quench.Pairings.Reset

/-!
# Orienting the chords with a phase at the marked cut
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Bethe.Pairings

open Four
open scoped Classical

variable {n m : ℕ}

/-- A down arrow is bit one. The two ends of every chord must have opposite bits. -/
def fits (A : Matching n) (y : Arrows n) := ∀ j, bits y (A.pair j) ≠ bits y j

def flux (y : Arrows n) (k : Fin (2*n)) :=
  ∑ j ∈ Iio k, sign (bits y j)

def factor (c x : ℝ) : ℂ := Complex.exp ((Real.pi:ℂ) * c * x * Complex.I)

/-- Moving the marked cut from zero to `k` multiplies each orientation by
the phase of the net signed number of arrows passed on the way. -/
def v (A : Matching n) (k : Fin (2*n)) (c : ℝ) (y : Half n) : ℂ :=
  if fits A y.val then factor c (flux y.val k) else 0

/-- Only closing a chord around the marked face depends on the twist. -/
def wt (p : State n) (i : Fin (2*n)) (c : ℝ) : ℝ :=
  if p.1.pair i = prev i then if p.2=i then 2*Real.cos (Real.pi*c) else 2 else 1

@[simp] theorem factor_zero (x : ℝ) : factor 0 x = 1 := by simp [factor]
@[simp] theorem factor_trivial (c : ℝ) : factor c 0 = 1 := by simp [factor]

theorem factor_add (c a b : ℝ) : factor c (a+b) = factor c a * factor c b := by
  simp [factor,mul_add,add_mul,Complex.exp_add]

theorem v_zero (A : Matching n) (k : Fin (2*n)) (y : Half n) :
    v A k 0 y = 0 ∨ v A k 0 y = 1 := by
  unfold v
  split <;> simp

theorem fits_short (y : Arrows n) : fits (short n) y ↔ ∀ j, vertical y j = 0 := by
  constructor
  · intro h j
    rw [vertical_zero]
    simpa using (h (site j false)).symm
  intro h k
  apply sites_cases _ k
  intro j b
  have he := (vertical_zero _ _).mp (h j)
  cases b
  · simpa using he.symm
  simpa using he

section
variable [NeZero n]

@[simp] theorem flux_zero (y : Arrows n) : flux y 0 = 0 := by
  exact sum_eq_zero fun j hj => absurd (mem_Iio.mp hj) (Fin.not_lt_zero j)

theorem v_short (c : ℝ) (y : Half n) :
    v (short n) 0 c y = if ∀ j, vertical y.val j = 0 then 1 else 0 := by
  simp only [v,fits_short,flux_zero,factor_trivial]

theorem v_origin (c : ℝ) (y : Half n) :
    v (origin n).1 (origin n).2 c y = if ∀ j, vertical y.val j = 0 then 1 else 0 :=
  v_short c y

end

theorem start_bits (k : Fin (2*n)) : (bits (Four.start n).val k).val = k.val % 2 := by
  apply sites_cases _ k
  intro j b
  cases b <;> rw [show (Four.start n).val = ((fun _ => 0),(fun _ => 1)) by rfl]
  · rw [bits_first]
    simp [site]
  rw [bits_second]
  simp [site,show (1:Bit).val = 1 by decide]

theorem fits_start (A : Matching n) : fits A (Four.start n).val := by
  intro i hi
  have he := congrArg ZMod.val hi
  rw [start_bits,start_bits] at he
  exact A.parity i he

@[simp] theorem v_start (A : Matching n) (k : Fin (2*n)) :
    v A k 0 (Four.start n) = 1 := by simp [v,fits_start]

end Quench.Bethe.Pairings
end
