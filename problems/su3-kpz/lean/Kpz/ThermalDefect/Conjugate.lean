import Kpz.ThermalDefect.MetricPhase
import Kpz.ThermalDefect.Upper

/-!
# A real representative of a conjugate pair

For every allowed displacement the exchange matrix intertwines the
ordered product with the inverse of its adjoint. In the interior
its square root gives one change of basis for the entire path.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}

open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows}

variable {F : ℝ → Term ι d} {H : ℝ → Term κ d}

open Kpz.Profile.Cut.Jet

variable {U : ℂ → Term ι d} {D : ℂ → Term κ d} {w : ℂ}

open Kpz.ThermalState.Fusion
variable {I J : Type*} [Fintype I] [Fintype J] {A : LaxFamily.Rep G ι}
    {P : PairSpectrum A V J} {C : Coordinates J I}


namespace Channel

variable {J' I' : Type*} [Fintype J'] [Fintype I']
    {S : PairSpectrum A A J'} {C' : Coordinates J' I'}


omit [NeZero d] in
lemma reflected_product (P : PairSpectrum A V J) (hp : Phases C) {z : ℂ}
    (hz : Strip.inside z) (hw : Strip.inside w) (e : star z = w) :
    (ordered (spectralGate P C) (spectralGate P C) z w)ᴴ *
      ordered (spectralGate P C) (spectralGate P C) w z = 1 := by
  have hf := reflected P hp (Or.inr hz)
  have hg := reflected P hp (Or.inr hw)
  rw [e] at hf
  rw [show star w = z by rw [← e,star_star]] at hg
  rw [ordered,ordered,conjTranspose_mul,gA_conjTranspose,gB_conjTranspose,
    Matrix.mul_assoc,← Matrix.mul_assoc (gA ι _),← map_mul,hf,map_one,Matrix.one_mul,
    ← map_mul,hg,map_one]

variable [Nonempty ι]

theorem conservation (h : C.Matches P) (hp : Phases C)
    (hs : C'.Matches S) (hc : Phases C') (u y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1/2) :
    let T := auxHom _ (Fin d) (swapM * spectralGate S C' (2*(y*Complex.I)))
    let W := ordered (spectralGate P C) (spectralGate P C)
      ((u:ℂ)+y*Complex.I) ((u:ℂ)-y*Complex.I)
    Wᴴ * T * W = T := by
  have hy'' : ((y:ℂ)*Complex.I).im ∈ Set.Icc 0 (1/2) := by simpa using And.intro hy hy'
  have he := complex_braid h hp hs hc u hy''
  have hr := reflected_product P hp (side u hy'').1 (side u hy'').2
    (by simp [sub_eq_add_neg])
  dsimp only
  change _ * auxHom _ (Fin d) _ = auxHom _ (Fin d) _ * _ at he
  rw [Matrix.mul_assoc,← he,
    ← Matrix.mul_assoc, hr, Matrix.one_mul]

theorem conjugate (Q : RationalSquare V) (h : C.Matches P) (hp : Phases C)
    (hs : C'.Matches S) (hc : Phases C') (ht : spectralGate S C' 0 = swapM)
    (u y : ℝ) (hy : 0 ≤ y) (hy' : y < 1/2) :
    RealPair (row Q h hp) ((u:ℂ)+y*Complex.I) ((u:ℂ)-y*Complex.I) := by
  obtain ⟨L,D,hl,hd,hw⟩ := metric hc ht hy hy'
  have hi : ((y:ℂ)*Complex.I).im ∈ Set.Icc 0 (1/2) := by simpa using And.intro hy hy'.le
  refine RealPair.of_metric (side u hi).1 (side u hi).2 L D hl hd ?_
  intro t
  have he := conservation h hp hs hc (u-t) y hy hy'.le
  dsimp only at he
  rw [← hw,Complex.ofReal_sub,show (u:ℂ)-t+y*Complex.I = u+y*Complex.I-t by ring,
    show (u:ℂ)-t-y*Complex.I = u-y*Complex.I-t by ring] at he
  exact he

end Channel
end Kpz.ThermalDefect
