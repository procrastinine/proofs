module

public import Kpz.Profile.WaveSquareProkhorov
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# The four matrix curves and their local coordinates

The first boolean index chooses the rapidity, either zero or one. The
second selects the input or output on that edge. Thus the incoming
pair is P,Q and the outgoing pair in reversed order is R,S.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Matrix
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

abbrev Address (n : ℕ) := Bool × Bool × Fin n × Fin n
abbrev Table (n : ℕ) := Address n → Curve
abbrev MatrixAt (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def rapidity (e : Bool) : ℝ := if e then 1 else 0

namespace Table

variable {n : ℕ}

def read (A : Table n) (e o : Bool) (z : ℂ) : MatrixAt n :=
  Matrix.of fun a c => A (e,o,a,c) z

def P (A : Table n) := A.read false false
def Q (A : Table n) := A.read true false
def R (A : Table n) := A.read true true
def S (A : Table n) := A.read false true

lemma continuous_read (e o : Bool) :
    Continuous (fun p : Table n × ℂ => p.1.read e o p.2) := by
  apply continuous_matrix
  intro a c
  exact ((continuous_apply (e,o,a,c)).comp continuous_fst).eval continuous_snd

lemma continuous_at (e o : Bool) (z : ℂ) :
    Continuous (fun A : Table n => A.read e o z) :=
  (continuous_read e o).comp (continuous_id.prodMk continuous_const)

lemma continuous_along (A : Table n) (e o : Bool) :
    Continuous (A.read e o) :=
  (continuous_read e o).comp (continuous_const.prodMk continuous_id)

theorem tendsto {X : Type*} {l : Filter X} {F : X → Table n}
    {A : Table n} (h : Tendsto F l (𝓝 A)) (i : Address n) :
    TendstoLocallyUniformly (fun j z => F j i z) (A i) l :=
  ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ((tendsto_pi_nhds.mp h) i)

end Table

end Kpz.Profile.UniformColour.Certificate.Square.Disk
