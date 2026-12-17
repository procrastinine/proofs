import Kpz.ThermalCurrent.VertexRayTransition
import Kpz.ThermalCurrent.VertexRayResolution
import Kpz.ThermalCurrent.VertexPowerJoint
import Kpz.Yangian.SpinorSquare

/-!
# The regular rational bond on every odd orthogonal spinor

From normalized type B roots and a spinor highest vector one obtains
the interaction without assuming a Clifford realization or a tensor
product decomposition. The logarithmic derivative is normalized to
vanish in maximal exterior degree. Its translates and rescalings are
all Hermitian invariant interactions satisfying the current test.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


open Kpz.ThermalRegister.Casimir
open scoped ComplexOrder

variable {N d n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {J : Type} [Fintype J] {U : RootBasis V (Fin n) J}
    {ρ μ η ξ : Fin n → ℝ} {δ : ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ}

namespace OddFrame

variable (D : OddFrame U) (H : RootFrame U ρ)
    (hx : U.HighestColumn (fun _ => 1/2) x)


variable {F : Type} [Fintype F] {Q : PairSpectrum V V F} {wt : F → Fin n → ℝ}
    {k : F ↪ Fin (n+1)} {i j : F} (P : Q.HighestSectors U U.H U.E wt)
    (hk : ∀ l, wt l = column (k l))

open SpinorSquare

def chart (V : Rep G (Fin d)) (k : F ↪ Fin (n+1)) : Coordinates F Unit where
  pos j _ := position n (k j).val
  axis _ := SpinorSquare.cost n
  base := -(N:ℝ)*V.cT
  gap j _ l hl := by
    apply cost_gap
    unfold position at hl
    split_ifs at hl <;> omega

include D H P hk in
lemma matches_chart [NeZero d] [Nonempty J] : (chart V k).Matches Q where
  spectral j := by
    rw [PowerPair.eigen H P,hk,D.casimir H]
    simp only [Coordinates.value,chart,Fintype.sum_unique,SpinorSquare.cost,
      inverse (show (k j).val ≤ n by omega)]
    ring
  step := by
    intro j i e
    have h := D.step H P hk e
    refine ⟨(),?_⟩
    have h₁ : position n (k j).val = position n (k i).val + 1 ∨
        position n (k i).val = position n (k j).val + 1 := by
      unfold position
      split_ifs <;> omega
    rcases h₁ with hj | hi
    · exact .inl ⟨hj,fun l hl => (hl (Subsingleton.elim _ _)).elim⟩
    exact .inr ⟨hi,fun l hl => (hl (Subsingleton.elim _ _)).elim⟩

include D H hx

theorem regular [NeZero d] [NeZero n] :
    ∃ (Q : RationalSquare V) (k : Fin Q.size ↪ Fin (n+1)),
      (k Q.root).val = n ∧ (chart V k).Matches Q.S.pair ∧
      Q.z = (chart V k).labels Q.root ∧
      Q.h8 = Q.S.bond (fun j => (chart V k).energy j - (chart V k).energy Q.root) := by
  have : Nonempty J := ⟨(D.short 0).choose⟩
  have hs := (D.common H hx).simple H.positive.ne'
  obtain ⟨m,T,ν,P,_,j,ht,hj⟩ := Reduction.square_of_simple H hx hs
  obtain ⟨k,hk⟩ := PowerPair.embedding H hx P (D.table H hx) hs
  have hk' : ∀ i, ν i = column (k i) := fun i => (hk i).trans (column_add (k i))
  have hm := D.matches_chart H P hk'
  let Q : RationalSquare V := ⟨m,T,j,(chart V k).labels j,hm.phases j,hj⟩
  refine ⟨Q,k,?_,hm,rfl,Reduction.bond_of_chart (Q:=Q) hm⟩
  change (k j).val = n
  by_contra h
  let i : Fin n := ⟨(k j).val,by omega⟩
  have hq := congrFun ((hk' j).symm.trans ht) i
  norm_num [column,i] at hq

theorem rational [NeZero d] [NeZero n] : Nonempty (RationalSquare V) := by
  obtain ⟨Q,_⟩ := D.regular H hx
  exact ⟨Q⟩

end OddFrame
end Kpz.ThermalCurrent
