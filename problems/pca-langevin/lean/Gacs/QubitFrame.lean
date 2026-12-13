import Gacs.CA

/-!
# A product frame near the depolarizing threshold

Use Pauli coordinates with the identity indexed by `none`. The two
Bloch vectors describe the output and the transposed input of a qubit
channel. There are two sets of products. One has equal Bloch vectors,
the other tilts the input vector by order `h`. The normal displacement
of the mean from the boundary is of order `h²`.
-/

open Finset
noncomputable section
namespace Gacs.Critical

abbrev Axis := Fin 3
abbrev Spin := Option Axis
abbrev Pair := Spin × Spin
abbrev Table := Pair → ℝ

/-- Two axes, two signs and the choice between the aligned and tilted sets. -/
abbrev Label := Axis × Axis × Bool × Bool × Bool

def sign (p : Bool) : ℝ := if p then 1 else -1
def tilt (h : ℝ) := 1 - 2 * h^2
def first (i : Axis) (p : Bool) (k : Axis) := if k = i then sign p else 0
def second (h : ℝ) (i j : Axis) (p q b : Bool) (k : Axis) :=
  if b then tilt h * first i p k + (if k = j ∧ j ≠ i then h * sign q else 0)
  else first i p k

def bloch (u : Axis → ℝ) : Spin → ℝ
  | none => 1
  | some i => u i

def atom (h : ℝ) (l : Label) (a : Pair) : ℝ :=
  let (i,j,p,q,b) := l
  bloch (first i p) a.1 * bloch (second h i j p q b) a.2

def physical (u : Axis → ℝ) := ∑ k, (u k)^2 ≤ 1

theorem sign_sq (p : Bool) : sign p ^ 2 = 1 := by cases p <;> norm_num [sign]

theorem first_valid (i : Axis) (p : Bool) : physical (first i p) := by
  simp [physical,first,ite_pow,sign_sq]

theorem second_valid {h : ℝ} (hh : h^2 ≤ 3/4) (i j : Axis) (p q b : Bool) :
    physical (second h i j p q b) := by
  cases b
  · exact first_valid i p
  have hb (k : Axis) : second h i j p q true k ^ 2 ≤
      (if k = i then tilt h ^ 2 else 0) + (if k = j then h^2 else 0) := by
    by_cases hi : k = i
    · subst k
      by_cases hj : i = j
      · subst j
        simp [second,first,mul_pow,sign_sq,sq_nonneg]
      · simp [second,first,hj,mul_pow,sign_sq]
    · by_cases hj : k = j
      · subst k
        simp [second,first,hi,mul_pow,sign_sq]
      · simp [second,first,hi,hj]
  refine (sum_le_sum (s := univ) fun k _ => hb k).trans ?_
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,tilt]
  nlinarith [mul_nonneg (sq_nonneg h) (sub_nonneg.mpr hh)]

/-- Pauli coordinates in the order (output, transposed input). -/
def mass (z : Table) := z (none,none)
def out (z : Table) (i : Axis) := z (some i,none)
def inp (z : Table) (i : Axis) := z (none,some i)
def corr (z : Table) (i j : Axis) := z (some i,some j)
def normal (z : Table) := mass z - ∑ i, corr z i i

def coord (h : ℝ) (z : Table) (l : Label) : ℝ :=
  let (i,j,p,q,b) := l
  let d := normal z / h^2
  if b then d + (if j ≠ i then 9 * sign q / h *
      (inp z j - out z j + 2 * sign p * corr z i j) else 0)
  else 6 * corr z i i - tilt h * d + 6 * sign p * out z i

def shrink (r : ℝ) : Spin → ℝ
  | none => 1
  | some _ => r

def depol (r : ℝ) (a : Pair) : ℝ :=
  if a.1 = a.2 then shrink r a.1 else 0

theorem normal_depol (r : ℝ) : normal (depol r) = 1-3*r := by
  simp [normal,mass,corr,depol,shrink,Axis]

theorem reference {h : ℝ} (hh : h ≠ 0) (l : Label) :
    coord h (depol ((1-h^2)/3)) l = 1 := by
  obtain ⟨i,j,p,q,b⟩ := l
  have hd : normal (depol ((1-h^2)/3)) / h^2 = 1 := by
    rw [normal_depol]
    field_simp
    ring
  cases b
  · simp only [coord,hd, Bool.false_eq_true, ite_false]
    simp [corr,out,depol,shrink,tilt]
    ring
  · simp only [coord,hd, ite_true]
    split
    next hji => simp [corr,inp,out,depol,hji.symm]
    next => simp

end Gacs.Critical
