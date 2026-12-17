import Kpz.ThermalCurrent.VertexRayPower
import Kpz.ThermalCurrent.VertexRaySymmetric

/-!
# Regular rational bonds on positive powers

Diagonal restriction gives distinct joint highest weights on the
physical square. Its interchange signs and rectangular coordinates
therefore determine a Yang–Baxter solution regular at the origin.
The derivative yields the interaction, and the current identity
determines it up to an additive scalar at any prescribed scale.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Reduction Kpz.ThermalVertex Kpz.ThermalRegister

variable {I I₀ L J : Type} [Fintype I] [Fintype I₀] [Fintype L] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {Γ : LongRoots I L} {Γ₀ : LongRoots I₀ L}
    {U : RootBasis V L J} {W : Rep G (Fin n)} {R : RootBasis W L J}

open Branching

namespace PowerRay

variable {p : ℕ}

/-- The tensor square has a swap-resolving rectangle chart. -/
theorem normalized_chart (h : PowerRay U ω ρ p) :
    ∃ (I : Type) (_ : Fintype I) (n : ℕ) (T : TensorSquare V (Fin n)),
      ∃ (D : Cominuscule T.pair p p I L) (j : Fin n), T.ε j = 1 ∧ ∀ i, D.m j i = 0 := by
  have hd := h.two_le
  have : NeZero d := ⟨by omega⟩
  have : Nonempty J := ⟨h.long.choose⟩
  let S := fundSetting G V hd
  obtain ⟨I,inst,Γ,⟨q⟩⟩ := Branching.cover (S:=S) h.frame h.grades h.long false
  obtain ⟨I₀,inst₀,Γ₀,⟨q₀⟩⟩ := Branching.cover (S:=S) h.frame h.grades h.long true
  obtain ⟨j,hj,_⟩ := h.long
  obtain ⟨i,_⟩ := q.step j hj
  have : Nonempty I := ⟨i⟩
  have H := SiteBase.of_covers (S:=S) h.frame h.highest h.grades q q₀
  obtain ⟨X,hX⟩ := h.highest
  have g := H.make_aux (S:=S) (U:=U) (A:=V) (R:=U) q q₀ h.grades h.positive (Matching.self U) hX
  obtain ⟨F,instF,Q,wt,D⟩ := (Matching.self U).product h.frame
  have hinj : Function.Injective wt := PowerPair.distinct h.frame hX D
    (fun η => by
      rw [PowerPair.levi_same (U:=U) rfl h.positive]
      exact g.simple η)
  obtain ⟨n,T,ν,D'⟩ := Reduction.square D hinj
  obtain ⟨root,ht,hs⟩ := symmetric_top D' hX
  obtain ⟨D'',hz⟩ := (SameRay.rectangle H h.grades q g h.positive le_rfl D' ht).1
  exact ⟨I,inst,n,T,D'',root,hs,hz⟩

theorem rectangle (h : PowerRay U ω ρ p) :
    ∃ (I : Type) (_ : Fintype I) (n : ℕ) (T : TensorSquare V (Fin n)),
      Nonempty (Cominuscule T.pair p p I L) := by
  obtain ⟨I,inst,n,T,D,_⟩ := h.normalized_chart
  exact ⟨I,inst,n,T,⟨D⟩⟩

/-- With the phase normalized at the highest weight, the logarithmic
derivative gives the rectangle formula without a scalar shift. -/
theorem regular (h : PowerRay U ω ρ p) :
    ∃ (I : Type) (_ : Fintype I) (Q : RationalSquare V)
      (D : Cominuscule Q.S.pair p p I L),
      (∀ i, D.m Q.root i = 0) ∧ Q.z = D.chart.labels Q.root ∧
      Q.h8 = Q.S.bond D.chart.energy := by
  have hd := h.two_le
  have : NeZero d := ⟨by omega⟩
  obtain ⟨I,inst,n,T,D,j,hs,hz⟩ := h.normalized_chart
  let Q : RationalSquare V := ⟨n,T,j,D.chart.labels j,D.phases j,hs⟩
  refine ⟨I,inst,Q,D,hz,rfl,?_⟩
  obtain ⟨z,he⟩ := T.unique_labels (TensorSquare.energy_rule (D.phases j)) D.physical_rule
  have h₀ := he j
  rw [(D.phases j).energy_root,D.energy] at h₀
  have hz' : z = 0 := by simpa [hz] using h₀.symm
  have he' : (fun k => (PairSpectrum.energy (D.chart.labels j) k).re) = D.chart.energy :=
    funext fun k => by rw [he k,hz',add_zero]
  exact congrArg T.bond he'

theorem rational (h : PowerRay U ω ρ p) : Nonempty (RationalSquare V) := by
  obtain ⟨_,_,Q,_⟩ := h.regular
  exact ⟨Q⟩

end PowerRay
end Kpz.ThermalCurrent
