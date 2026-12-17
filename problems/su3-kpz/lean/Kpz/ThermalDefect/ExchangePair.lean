import Kpz.ThermalDefect.WeightedPair
import Kpz.ThermalDefect.Channel

/-!
# The interchange in register order

The Yang--Baxter identity is written on a tensor product of three
factors. After associating the registers together, a swap changes
it into an ordinary intertwining identity between two ordered rows.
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

omit [NeZero d] in
lemma left_swap (X : Term ι d) :
    auxHom _ (Fin d) (swapM : Mat (ι × ι)) * gA ι X =
      gB ι X * auxHom _ (Fin d) swapM := by
  ext ⟨⟨a,b⟩,x⟩ ⟨⟨c,e⟩,y⟩
  simp [auxHom_apply,Matrix.mul_apply,Fintype.sum_prod_type,swapM,Matrix.one_apply,
    gA_apply,gB_apply,ite_and]

omit [NeZero d] in
lemma right_swap (X : Term ι d) :
    auxHom _ (Fin d) (swapM : Mat (ι × ι)) * gB ι X =
      gA ι X * auxHom _ (Fin d) swapM := by
  ext ⟨⟨a,b⟩,x⟩ ⟨⟨c,e⟩,y⟩
  simp [auxHom_apply,Matrix.mul_apply,Fintype.sum_prod_type,swapM,Matrix.one_apply,
    gA_apply,gB_apply,ite_and]

omit [NeZero d] in
lemma exchange {T : Mat (ι × ι)} {X Y : Term ι d}
    (h : emb12 T * emb13 X * emb23 Y = emb23 Y * emb13 X * emb12 T) :
    Wire (swapM * T) (gA ι Y * gB ι X) (gA ι X * gB ι Y) := by
  let L := reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc ι ι (Fin d)).symm
  have k : L (emb12 T) = auxHom _ _ T := by
    ext ⟨⟨a,b⟩,x⟩ ⟨⟨a',b'⟩,y⟩
    change emb12 T (a,b,x) (a',b',y) = _
    rw [emb12_apply, auxHom_apply,kronecker_apply, Matrix.one_apply]
  have l : L (emb13 X) = gA ι X := by
    ext ⟨⟨a,b⟩,x⟩ ⟨⟨a',b'⟩,y⟩
    change emb13 X (a,b,x) (a',b',y) = _
    rw [emb13_apply,gA_apply]
  have r : L (emb23 Y) = gB ι Y := by
    ext ⟨⟨a,b⟩,x⟩ ⟨⟨a',b'⟩,y⟩
    change emb23 Y (a,b,x) (a',b',y) = _
    rw [emb23_apply,gB_apply,mul_comm]
  have he := congrArg L h
  simp only [map_mul, k, l, r] at he
  change _ * auxHom _ (Fin d) (swapM * T) = auxHom _ _ (swapM * T) * _
  rw [map_mul,← Matrix.mul_assoc,Matrix.mul_assoc (gA ι Y),← left_swap,
    ← Matrix.mul_assoc,← right_swap,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_assoc (gB ι Y),← he]
  simp only [Matrix.mul_assoc]

variable {J' I' : Type*} [Fintype J'] [Fintype I']
    {S : PairSpectrum A A J'} {C' : Coordinates J' I'}

theorem braid [Nonempty ι] (h : C.Matches P) (hp : Phases C)
    (hs : C'.Matches S) (hc : Phases C') (x y : ℝ) :
    Wire (swapM * spectralGate S C' (x-y))
      (ordered (spectralGate P C) (spectralGate P C) y x)
      (ordered (spectralGate P C) (spectralGate P C) x y) := by
  have he := S.yang_baxter P P (raw_continuous hc) (raw_continuous hp)
    (raw_continuous hp) (raw_ratio hs) (raw_ratio h) (raw_ratio h) x y 0
  rw [sub_zero, sub_zero] at he
  rw [← Complex.ofReal_sub]
  exact exchange he

end Channel
end Kpz.ThermalDefect
