module

public import Squeezing.WaveQuantumHolstein

@[expose] public section

/-!
# Commutators at the two ends of a bond
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset


abbrev Block (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  Module.End ℂ (ℕ → ℕ → E)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A B : Mode E} {X Y : Block E} {v : ℕ → ℕ → E}
variable {l k : ℕ} {R s c d : ℝ}

def left (A : Mode E) : Block E where
  toFun v i j := A (fun h => v h j) i
  map_add' v w := by
    funext i j
    change A ((fun h => v h j)+(fun h => w h j)) i = _
    rw [map_add]
    rfl
  map_smul' z v := by
    funext i j
    change A (z • (fun h => v h j)) i = _
    rw [map_smul]
    rfl

def right (A : Mode E) : Block E where
  toFun v i := A (v i)
  map_add' v w := by funext i; simp
  map_smul' z v := by funext i; simp

def pair (A B : Mode E) : Block E := left A * right B

theorem left_apply (A : Mode E) (v : ℕ → ℕ → E) (i j : ℕ) :
    left A v i j = A (fun h => v h j) i := rfl

theorem right_apply (A : Mode E) (v : ℕ → ℕ → E) (i : ℕ) :
    right A v i = A (v i) := rfl

theorem left_sub (A B : Mode E) : left (A-B) = left A-left B := rfl
theorem right_sub (A B : Mode E) : right (A-B) = right A-right B := rfl
theorem left_mul (A B : Mode E) : left (A*B) = left A*left B := rfl
theorem right_mul (A B : Mode E) : right (A*B) = right A*right B := rfl

theorem left_letter (b : Bool) (B : Mode E) :
    left (letter b) * right B = right B * left (letter b) := by
  apply LinearMap.ext
  intro v
  funext i
  cases b
  · change (Real.sqrt (i+1):ℂ) • B (v (i+1)) = B ((Real.sqrt (i+1):ℂ) • v (i+1))
    rw [map_smul]
  change (Real.sqrt i:ℂ) • B (v (i-1)) = B ((Real.sqrt i:ℂ) • v (i-1))
  rw [map_smul]

theorem right_letter (b : Bool) (A : Mode E) :
    right (letter b) * left A = left A * right (letter b) := by
  apply LinearMap.ext
  intro v
  funext i j
  cases b
  · change (Real.sqrt (j+1):ℂ) • A (fun h => v h (j+1)) i =
      A ((Real.sqrt (j+1):ℂ) • fun h => v h (j+1)) i
    rw [map_smul]
    rfl
  change (Real.sqrt j:ℂ) • A (fun h => v h (j-1)) i =
    A ((Real.sqrt j:ℂ) • fun h => v h (j-1)) i
  rw [map_smul]
  rfl

theorem bracket_left (b : Bool) (A B : Mode E) :
    bracket (left (letter b)) (pair A B) = pair (bracket (letter b) A) B := by
  rw [pair,bracket_mul,bracket,bracket,left_letter,sub_self,mul_zero,add_zero,
    pair,bracket,left_sub,left_mul,left_mul]

theorem bracket_right (b : Bool) (A B : Mode E) :
    bracket (right (letter b)) (pair A B) = pair A (bracket (letter b) B) := by
  rw [pair,bracket_mul,bracket,right_letter,sub_self,zero_mul,zero_add,
    pair,bracket,bracket,right_sub,right_mul,right_mul]

/-- The first bit selects the site, the second bit the ladder. -/
def input : Bool × Bool → Block E
  | (false,b) => left (letter b)
  | (true,b) => right (letter b)

def select (side : Bool) : List (Bool × Bool) → List Bool
  | [] => []
  | (i,b)::xs => if i = side then b::select side xs else select side xs

theorem length_select (xs : List (Bool × Bool)) :
    (select false xs).length+(select true xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    obtain ⟨a,b⟩ := t
    cases a <;> simp [select] <;> omega

theorem nested_pair (xs : List (Bool × Bool)) (A B : Mode E) :
    nested (xs.map input) (pair A B) =
      pair (nested ((select false xs).map letter) A) (nested ((select true xs).map letter) B) := by
  induction xs generalizing A B with
  | nil => rfl
  | cons t xs ih =>
    obtain ⟨a,b⟩ := t
    cases a <;> simp [select,input,nested,bracket_left,bracket_right,ih]

end Squeezing.WaveQuantum
