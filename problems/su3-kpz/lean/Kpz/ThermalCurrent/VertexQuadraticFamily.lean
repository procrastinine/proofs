import Kpz.ThermalCurrent.VertexQuadraticAssembly
import Kpz.ThermalCurrent.VertexQuadraticTables
import Kpz.ThermalCurrent.VertexQuadraticExchange

/-!
# A quadratic auxiliary family at every width

The highest long root specifies the auxiliary irreducibles and the
highest short root specifies the physical spin. All widths use the
same tower, including the one-dimensional summand at its base.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.ThermalRegister.Casimir
open Reduction PairSpectrum

namespace ShortRoot

variable {Z Z' Z'' : Stage G} {B : Rep G (Fin N)} {t : Matrix (Fin N) Unit ℂ}

open Quadratic

open Branching

variable {L J : Type} [Fintype L] [Fintype J] {S : Kpz.LaxFamily.Setting N d}
    {U : RootBasis S.V L J} {ρ θ ν τ : L → ℝ} {x : Matrix (Fin d) Unit ℂ}

theorem Chain.family (C : Chain U ρ θ ν τ h) (hx : U.HighestColumn ν x) :
    S.𝔤.Cadj = 2*h ∧ ∃ T : Ladder S.V h, C.Generated T.toTower := by
  have : NeZero N := ⟨S.N_pos.ne'⟩
  have : NeZero d := ⟨by have := S.two_le; omega⟩
  have : Nonempty J := ⟨C.highest.choose⟩
  obtain ⟨T,hT⟩ := C.tower hx
  refine ⟨?_,T.ladder S.cV_pos,hT⟩
  obtain ⟨B,t,hb,ht,_⟩ := hT.primitive
  have hn : θ ≠ 0 := fun hz => by simpa [hz] using C.norm
  have hr := (onRep_matches U S.cV_pos.ne' B).frame C.frame (nontrivial ht hn)
  rw [← adjoint_size (S:=S) hb,hr.casimir ht,C.cas]

theorem g2_ladder (H : RootFrame U ρ) (e : Fin 6 ≃ J)
    (hu : G2Table.data.Realized U e) (hx : U.HighestColumn (U.rootWeight (e 3)) x) :
    S.𝔤.Cadj = 8 ∧ (N:ℝ)*S.V.cT = 4 ∧
      ∃ (C : Chain U ρ (U.rootWeight (e 5)) (U.rootWeight (e 3)) (U.rootWeight (e 0)) 4)
        (T : Ladder S.V 4), C.Generated T.toTower := by
  have : Nonempty J := ⟨e 0⟩
  have : NeZero d := ⟨by have := S.two_le; omega⟩
  have H' := G2Table.raising.chain G2Table.path hu H
  rw [Data.vector_root] at H'
  norm_num [Data.root,show G2Table.data.highest = 3 from rfl] at H'
  obtain ⟨ha,hT⟩ := H'.family hx
  refine ⟨by norm_num at ha; exact ha,?_,H',hT⟩
  have hv := hu.value H G2Table.data.site
  have he : G2Table.data.value G2Table.data.site = 24 := by
    simp only [Data.value,Fin.sum_univ_succ,Fin.sum_univ_zero]
    decide
  rw [he,Data.site,Data.vector_root,show G2Table.data.highest = 3 from rfl,
    show G2Table.data.scale = 6 from rfl] at hv
  rw [H.casimir hx]
  norm_num at hv
  linarith

theorem f4_ladder (H : RootFrame U ρ) (e : Fin 24 ≃ J)
    (hu : F4Table.data.Realized U e) (hx : U.HighestColumn (U.rootWeight (e 0)) x) :
    S.𝔤.Cadj = 18 ∧ (N:ℝ)*S.V.cT = 12 ∧
      ∃ (C : Chain U ρ (U.rootWeight (e 10)) (U.rootWeight (e 0)) (U.rootWeight (e 19)) 9)
        (T : Ladder S.V 9), C.Generated T.toTower := by
  have : Nonempty J := ⟨e 0⟩
  have : NeZero d := ⟨by have := S.two_le; omega⟩
  have H' := F4Table.raising.chain F4Table.path hu H
  rw [Data.vector_root] at H'
  norm_num [Data.root,show F4Table.data.highest = 0 from rfl] at H'
  obtain ⟨ha,hT⟩ := H'.family hx
  refine ⟨by norm_num at ha; exact ha,?_,H',hT⟩
  have hv := hu.value H F4Table.data.site
  have he : F4Table.data.value F4Table.data.site = 48 := by
    simp only [Data.value,Fin.sum_univ_succ,Fin.sum_univ_zero]
    decide
  rw [he,Data.site,Data.vector_root,show F4Table.data.highest = 0 from rfl,
    show F4Table.data.scale = 4 from rfl] at hv
  rw [H.casimir hx]
  norm_num at hv
  linarith

end ShortRoot
end Kpz.ThermalCurrent
