import Kpz.ThermalCurrent.VertexRayPathStep

/-!
# Regularity from an integer Gram table

An irreducible site whose root data meet the short-root path tests
admits a regular Yang–Baxter solution on its physical square. Its
derivative at the origin is fixed by the path costs and the symmetric
top, and the local current identity characterizes the resulting
affine family.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Kpz.ThermalVertex Kpz.ThermalRegister

variable {I I₀ L J : Type} [Fintype I] [Fintype I₀] [Fintype L] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {Γ : LongRoots I L} {Γ₀ : LongRoots I₀ L}
    {U : RootBasis V L J} {W : Rep G (Fin n)} {R : RootBasis W L J}

open Branching
open scoped ComplexOrder

namespace ShortRoot

variable {η ξ μ : L → ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ} {z w : Matrix Unit (Fin d) ℂ}


variable {E F : One d} {u : L → ℝ} {i j k p : J} {y : Matrix (Fin d) Unit ℂ}


variable {r m' : ℕ}

namespace Data

variable {D : Data r m'} {e : Fin r ≃ J} (P : D.Path) (h : D.Realized U e)
    (H : RootFrame U ρ)

variable {F : Type} [Fintype F] {T : TensorSquare V F} {wt : F → L → ℝ}
    (C : T.pair.HighestSectors U U.H U.E wt)
    {f : F ↪ Fin m'} (hf : ∀ j, wt j = D.jointWeight U e (D.label (f j)))
    {a b : F}

def chart (P : D.Path) (V : Rep G (Fin d)) (f : F ↪ Fin m') : Coordinates F Unit where
  pos j _ := (f j).val
  axis _ l := (D.cost l:ℝ) / (D.scale:ℝ) / 2
  base := -(N:ℝ)*V.cT
  gap j _ l hl := by
    have hm := P.gaps ⟨l,by omega⟩ (by dsimp; omega)
    have hh : (D.cost (l+1) : ℝ) ≠ D.cost l := by exact_mod_cast hm
    intro he
    exact hh ((div_left_inj₀ (positive P).ne').mp ((div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)).mp he))

include P h H

include C hf in
theorem Realized.matches_chart [NeZero d] : (chart P V f).Matches T.pair where
  spectral j := by
    have : Nonempty J := ⟨e D.highest⟩
    have hh := h.score H (D.label (f j))
    rw [P.casimir] at hh
    rw [PowerPair.eigen H C,hf,show rootCasimir ρ (D.jointWeight U e (D.label (f j))) =
      (D.cost (f j).val:ℝ)/D.scale from (eq_div_iff (positive P).ne').mpr (by rw [mul_comm,hh])]
    simp only [Coordinates.value,chart,Fintype.sum_unique]
    ring
  step := by
    intro j k he
    refine ⟨(),?_⟩
    rcases h.step P H C hf he with hj|hk
    · exact .inl ⟨hj,fun l hl => (hl (Subsingleton.elim _ _)).elim⟩
    exact .inr ⟨hk,fun l hl => (hl (Subsingleton.elim _ _)).elim⟩

theorem Realized.regular [NeZero d] (hx : U.HighestColumn (D.root U e) x) :
    ∃ (Q : RationalSquare V) (f : Fin Q.size ↪ Fin m'),
      f Q.root = D.top ∧ (chart P V f).Matches Q.S.pair ∧
      Q.z = (chart P V f).labels Q.root ∧
      Q.h8 = Q.S.bond (fun j => (chart P V f).energy j - (chart P V f).energy Q.root) := by
  have : Nonempty J := ⟨e D.highest⟩
  have hs := ShortRoot.simple H hx (h.shortest P) (h.generates P)
  obtain ⟨m,T,ν,C,_,j,ht,hj⟩ := Reduction.square_of_simple H hx hs
  obtain ⟨f,hf⟩ := h.labels P H C hx
  have hm := h.matches_chart P H C hf
  let Q : RationalSquare V := ⟨m,T,j,(chart P V f).labels j,hm.phases j,hj⟩
  refine ⟨Q,f,?_,hm,rfl,Reduction.bond_of_chart (Q:=Q) hm⟩
  change f j = D.top
  apply P.unique
  rw [hf,jointWeight] at ht
  have hh := h.inner D.site (D.label (f j))
  rw [add_left_cancel ht,← vector_site, h.inner] at hh
  exact_mod_cast hh.symm

theorem Realized.rational [NeZero d] (hx : U.HighestColumn (D.root U e) x) :
    Nonempty (RationalSquare V) := by
  obtain ⟨Q,_⟩ := h.regular P H hx
  exact ⟨Q⟩

end Data
end ShortRoot
end Kpz.ThermalCurrent
