import Kpz.Profile.WaveSquareAdvance
import Kpz.Profile.WaveSquareFlags
import Kpz.Profile.WaveSquareLift
import Kpz.Profile.WaveSquareFlagPair
import Kpz.Profile.WaveSquareObliqueLaw

/-!
# Ranks and operators in the two-flag decomposition

An increasing flag gives the past planes. The second increasing flag
records the orthogonal complements of the future planes. The ranks
of both flags are rounded down on the same grid.
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

open Angular Angular.RankOne

variable {n m a b j l r : ℕ} {w : ℝ}

def grid (w : ℝ) (i : ℕ) := ⌊(i:ℝ)*w⌋₊

structure Lattice (n m : ℕ) (w : ℝ) : Prop where
  positive : 0 < m
  wide : 100 ≤ w
  exact_size : m*w=(n:ℝ)

def Transverse (U V : Group n) : Prop :=
  ∀ {r j : ℕ} (hr : r ≤ n) (hj : j ≤ n), j ≤ r →
    let A := (columns U.val hr)ᴴ * columns V.val hj
    (Aᴴ * A).PosDef

structure Regular (U V : Group n) : Prop where
  direct : Transverse U V
  reverse : Transverse V U

namespace Lattice

variable (P : Lattice n m w)

include P

lemma nonneg : 0 ≤ w := by linarith only [P.wide]

lemma grid_last : grid w m = n := by rw [grid,P.exact_size,Nat.floor_natCast]

lemma grid_mono : Monotone (grid w) :=
  fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast h) P.nonneg)

lemma grid_le (hi : j ≤ m) : grid w j ≤ n :=
  (P.grid_mono hi).trans_eq P.grid_last

lemma upper (i : Fin m) : grid w (i.val+1) ≤ n := P.grid_le i.isLt

lemma lower (i : Fin m) : grid w (i.val-2) ≤ n := P.grid_le (by omega)

lemma exclude (i : Fin m) : grid w (i.val-1) ≤ n := P.grid_le (by omega)

lemma grid_high (i : ℕ) : (grid w i : ℝ) ≤ i*w :=
  Nat.floor_le (mul_nonneg (by positivity) P.nonneg)

omit P in
lemma grid_low (w : ℝ) (i : ℕ) : i*w < (grid w i : ℝ)+1 := Nat.lt_floor_add_one _

lemma spacing {i : ℕ} (h : i < j) :
    0.99*((j:ℝ)-i)*w ≤ (grid w j:ℝ)-grid w i := by
  have hi : (i:ℝ)+1 ≤ j := by exact_mod_cast h
  have hx : 100 ≤ ((j:ℝ)-i)*w := P.wide.trans
    (le_mul_of_one_le_left P.nonneg (by linarith))
  linarith only [hx,P.grid_high i,grid_low w j]

lemma width (i : Fin m) : (grid w (i.val+1) : ℝ) - grid w (i.val-2) ≤ 3.01*w := by
  have h : ((i.val+1:ℕ):ℝ) ≤ ((i.val-2:ℕ):ℝ)+3 := by exact_mod_cast (show i.val+1 ≤ i.val-2+3 by omega)
  linarith only [mul_le_mul_of_nonneg_right h P.nonneg,P.grid_high (i.val+1),
    grid_low w (i.val-2), P.wide]

lemma lt (i : Fin m) : grid w (i.val-2) < grid w (i.val+1) := by
  have h : ((i.val-2:ℕ):ℝ)+1 ≤ ((i.val+1:ℕ):ℝ) := by exact_mod_cast (show i.val-2+1 ≤ i.val+1 by omega)
  have h' := mul_le_mul_of_nonneg_right h P.nonneg
  have hz : (grid w (i.val-2) : ℝ) < grid w (i.val+1) := by
    linarith only [h',P.grid_high (i.val-2),grid_low w (i.val+1),P.wide]
  exact_mod_cast hz

lemma now (j : Fin (m+1)) : grid w j.val ≤ n := P.grid_le (by omega)

lemma prior (j : Fin (m+1)) : grid w (j.val-1) ≤ n := P.grid_le (by omega)

variable (U V : Group n)

def E (i : Fin m) := window (columns U.val (P.upper i)) (columns V.val (P.exclude i))

def J (j : Fin (m+1)) := window (columns U.val (P.now j)) (columns V.val (P.prior j))

def R₀ (j : Fin (m+1)) : Operator n :=
  if j.val = m then 1 else inverseOn (screen U.val (P.now j)) (screen V.val (P.prior j))

def B (j : Fin (m+1)) : Operator n :=
  if j.val = m then 0 else (inverseOn (screen V.val (P.now j)) (screen U.val (P.prior j)))ᴴ

def X (U : Group n) (i : Fin m) := layer U (P.lower i) (P.upper i)

def L (i : Fin m) := (inverseOn (P.X U i) (P.E U V i))ᴴ

def split (U' V' : Group n) (M N : Fin m → Operator n) (factor : Fin m → ℂ) : Split n m where
  R₀ := P.R₀ U V
  B := P.B U V
  J := P.J U V
  E := P.E U V
  E' := P.E U' V'
  F := P.E V U
  X := P.X U
  Y := P.X U'
  L := P.L U' V'
  M := M
  N := N
  factor := factor

end Lattice

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
