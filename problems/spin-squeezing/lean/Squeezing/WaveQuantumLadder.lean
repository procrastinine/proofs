module

public import Squeezing.WaveQuantumRadical

@[expose] public section

/-!
# The canonical commutation relations on number sequences
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset


/-- The algebraic formulas make sense on all sequences. Bounds below
are first obtained on finite occupation intervals. The values may
lie in an arbitrary space of spectator degrees of freedom. -/
abbrev Mode (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  Module.End ℂ (ℕ → E)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A B : Mode E} {ψ : ℕ → E} {r n m l q : ℕ} {R D c d : ℝ}

def down : Mode E where
  toFun v i := (Real.sqrt (i+1):ℂ) • v (i+1)
  map_add' v w := by funext i; simp [smul_add]
  map_smul' a v := by funext i; simp [smul_comm a]

def up : Mode E where
  toFun v i := (Real.sqrt i:ℂ) • v (i-1)
  map_add' v w := by funext i; simp [smul_add]
  map_smul' a v := by funext i; simp [smul_comm a]

def diag (f : Weight) : Mode E where
  toFun v i := (f i:ℂ) • v i
  map_add' v w := by funext i; simp [smul_add]
  map_smul' a v := by funext i; simp [smul_comm a]

theorem down_apply (v : ℕ → E) (i : ℕ) :
    down v i = (Real.sqrt (i+1):ℂ) • v (i+1) := rfl

theorem up_apply (v : ℕ → E) (i : ℕ) :
    up v i = (Real.sqrt i:ℂ) • v (i-1) := rfl

theorem diag_apply (f : Weight) (v : ℕ → E) (i : ℕ) :
    diag f v i = (f i:ℂ) • v i := rfl

section
variable {X : Type*} [Ring X]

def bracket (a b : X) := a*b-b*a

def nested : List X → X → X
  | [], b => b
  | a::xs, b => nested xs (bracket a b)

theorem bracket_mul (a b c : X) :
    bracket a (b*c) = bracket a b*c+b*bracket a c := by
  simp only [bracket,mul_sub,sub_mul,mul_assoc]
  abel

theorem bracket_add (a b c : X) :
    bracket a (b+c) = bracket a b+bracket a c := by
  simp only [bracket,mul_add,add_mul]
  abel

theorem nested_append (xs ys : List X) (b : X) :
    nested (xs++ys) b = nested ys (nested xs b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons a xs ih => exact ih (bracket a b)
end

theorem bracket_smul (A B : Mode E) (z : ℂ) :
    bracket A (z • B) = z • bracket A B := by
  rw [bracket,bracket,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem down_up (v : ℕ → E) (i : ℕ) :
    down (up v) i = (i+1:ℂ) • v i := by
  rw [down_apply,up_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,smul_smul,
    ←Complex.ofReal_mul,←sq,Real.sq_sqrt (by positivity)]
  push_cast
  rfl

theorem up_down (v : ℕ → E) (i : ℕ) :
    up (down v) i = (i:ℂ) • v i := by
  cases i with
  | zero => simp [up_apply]
  | succ i =>
    rw [up_apply,down_apply,Nat.succ_sub_one,Nat.cast_succ,smul_smul,
      ←Complex.ofReal_mul,←sq,Real.sq_sqrt (by positivity)]
    push_cast
    rfl

theorem ccr : bracket (down : Mode E) up = 1 := by
  apply LinearMap.ext
  intro v
  funext i
  change down (up v) i - up (down v) i = v i
  rw [down_up,up_down]
  module

def back (f : Weight) (x : ℤ) := f (x-1)-f x

theorem down_diag (f : Weight) : bracket (down : Mode E) (diag f) = diag (jump f)*down := by
  apply LinearMap.ext
  intro v
  funext i
  change down (diag f v) i - diag f (down v) i = diag (jump f) (down v) i
  rw [down_apply,diag_apply,diag_apply,diag_apply,down_apply,jump]
  push_cast
  module

theorem up_diag (f : Weight) : bracket (up : Mode E) (diag f) = diag (back f)*up := by
  apply LinearMap.ext
  intro v
  funext i
  change up (diag f v) i - diag f (up v) i = diag (back f) (up v) i
  cases i with
  | zero => simp [up_apply,diag_apply]
  | succ i =>
    rw [up_apply,diag_apply,diag_apply,diag_apply,up_apply,back,Nat.succ_sub_one,
      Nat.cast_succ]
    push_cast
    rw [add_sub_cancel_right]
    module

def letter : Bool → Mode E
  | true => up
  | false => down

end Squeezing.WaveQuantum
