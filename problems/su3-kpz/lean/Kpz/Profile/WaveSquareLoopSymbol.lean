module

public import Kpz.Profile.WaveSquareMatrixSymbol
public import Kpz.Profile.WaveSquareTurns

/-!
# The four edge multipliers and their inverses

In the balanced coordinate the first pair of edge values depends on
−1−z and the other pair on 1+1/z. Reflection of the local coordinate
produces the inverse on either edge.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Schur Square.Cauchy Disk Symbol

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def coordinate (e : Bool) (x : Point) :=
  if e then far 1 (mode 1 x) else near 1 (mode 1 x)

lemma continuous_coordinate (e : Bool) : Continuous (coordinate e) := by
  have hm : Continuous (mode 1) := (fourier _).continuous
  cases e
  · exact continuous_const.sub (hm.div_const _)
  · exact continuous_const.add (continuous_const.div hm (active 1))

variable {n : ℕ} (A : Disk.Table n) (e o : Bool)

def flag : Symbol.Table n := Matrix.of fun i j =>
  ⟨fun x => A.read e o (coordinate e x) i j,
    (A (e,o,i,j)).continuous.comp (continuous_coordinate e)⟩

def dualFlag : Symbol.Table n := Matrix.of fun i j =>
  ⟨fun x => (A.read e o (conj (coordinate e x)))ᴴ i j,
    Complex.continuous_conj.comp ((A (e,o,j,i)).continuous.comp
      (Complex.continuous_conj.comp (continuous_coordinate e)))⟩

def wave := dualFlag A true true * flag A false false

def dualWave := dualFlag A false false * flag A true true

lemma wave_at (x : Point) : value x (wave A) = Disk.Table.loop 1 (mode 1 x) A := by
  rw [wave,map_mul]
  rfl

lemma dualWave_at (x : Point) : value x (dualWave A) = Disk.Table.back 1 (mode 1 x) A := by
  rw [dualWave,map_mul]
  rfl

variable {A}

lemma inverse_flag (h : A.Factorization) (e o : Bool) : dualFlag A e o * flag A e o = 1 := by
  apply ext_value
  intro x
  rw [map_mul,map_one]
  exact h.reflect _ _ _

lemma inverse_wave (h : A.Factorization) : dualWave A * wave A = 1 := by
  apply ext_value
  intro x
  rw [map_mul,map_one,wave_at,dualWave_at]
  exact h.inverse _ _

lemma wave_other (h : A.Factorization) :
    wave A = flag A false true * dualFlag A true false := by
  apply ext_value
  intro x
  rw [map_mul,wave_at]
  exact h.other zero_lt_one (active _ _)

variable {K₀ : Op Space}

lemma wave_operator [NeZero n]
    (hk : ∀ i : ℤ, K₀ (basis i) = if 0 ≤ i then basis i else -(basis i))
    (h : A.Factorization) :
    av (applyMatrix (dualWave A) * block n K₀ * applyMatrix (wave A)) =
      K₀ + Kernels.operator (Circle.correction (h.holomorphic 1)) := by
  refine oblique hk (inverse_wave h) ?_ _ ?_
  · intro i j
    refine ⟨fun p => Disk.Table.loop 1 p.2 A i j,?_,?_⟩
    · intro p hp
      exact (h.forward 1 differentiableAt_snd hp.2 i j).differentiableWithinAt
    intro x y
    exact congrArg (fun M => M i j) (wave_at A y).symm
  intro x y
  rw [wave_at,dualWave_at]
  rfl

end Kpz.Profile.UniformColour.Certificate.Square.Circle
