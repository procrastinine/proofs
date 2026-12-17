import Kpz.ThermalRegister.CurrentEstimates
import Kpz.ThermalRegister.CellOverlap
import Kpz.ThermalCells.CellSweep

/-!
# Marked current estimates for arbitrary groups of consecutive sites

A block of cells can be expanded one microscopic scattering at a time.
This retains all ordered pairs inside each cell, and the additive
correction is a sum of translates of a single microscopic observable.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {η : Bond d} {h : Two d} {σ β : ℝ} {v y : Fin N → ℝ}

open Kpz.Yangian.Cells Kpz.ThermalTransport Kpz.ThermalHierarchy
namespace Cell

variable {m : ℕ} [NeZero m]

open Kpz.Profile (normalizedHS)

def grouped (ξ : Bond (d^m)) (β : ℝ) (j : Obs (d^m) 2) : Readout d m ξ β j where
  read :=
    { toFun := fun A => markedPair ξ β j (fun n => cellMap d m n (A (m*n)))
      map_add' := by
        intro A B
        ext1 b
        simp only [markedPair,Pi.add_apply,map_add,Matrix.mul_add,ntr_add]
      map_smul' := by
        intro z A
        ext1 b
        simp only [markedPair,Pi.smul_apply,map_smul,RingHom.id_apply,Matrix.mul_smul,
          ntr_smul,smul_eq_mul] }
  bound := by
    intro B b
    refine (test_bound ξ β j (fun n => cellMap d m n (B (m*n))) b).trans_eq ?_
    rw [cellMap,Matrix.coe_reindexAlgEquiv,reindex_norm]

omit [NeZero m] in
lemma detects {ξ : Bond (d^m)} {q : One (d^m)} {R : Gate α d}
    (hR : CurrentSymmetry ξ q (cellGate R m)) (β : ℝ) :
    (grouped ξ β (ξ.jcur2 q)).detects R (cellGate R m) := by
  intro Z H b
  have hz := hR.mark_zero β b
  simp only [localPair,grouped,LinearMap.coe_mk,AddHom.coe_mk,markedPair,
    vertexMoment_cellGate]
  simp only [full_identity,map_add,map_smul,map_one,Matrix.mul_add,
    Matrix.mul_smul,Matrix.mul_one,ntr_add,ntr_smul,hz,mul_zero,add_zero]

variable (B : RationalSquare V) {c : Flows} (hc : Periodic.width c + 1 ≤ m)

theorem marked_estimates {h₀ K : ℝ} (hv : 0 < V.cT) (hh : 0 < h₀)
    (hs : SingleSpin V) (v : Fin N → ℝ)
    (β : ℝ) (S : Scale (Z (B.cellEnergy hc) β)) (hk : 0 ≤ K) :
    ∃ T C : ℝ, 0 < T ∧ 0 ≤ C ∧
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {s : ℕ}
      (P : Quadratic V α s h₀), 1 ≤ s → ∀ u : ℝ, (s:ℝ) ≤ u → (s:ℝ)/u ≤ T →
      ∀ ρ : Mat α, Smooth (alphabet P) (s:ℝ)⁻¹ (ρ-1) (K*((s:ℝ)/u)^2) →
      ∀ k : ℝ, let ε := (s:ℝ)⁻¹
               let t := (s:ℝ)/u
               let ξ := B.cellEnergy hc
               let f := marked ξ β (law ξ β S) (cellGate (P.gate u) m) ρ
                 (ξ.jcur2 (cellSpin (V.act v) m)) k
               (∀ X, ‖f X‖ ≤ C * (ε^2*t^3 + |k| * ε*t^2) * normalizedHS X) ∧
               ‖f (generator P v) - (multiplier P u:ℂ) *
                 (Kpz.ThermalHierarchy.overlap (B.moment v) G.Cadj c β:ℂ)‖ ≤
                 C * (ε^2*t^4 + |k| * ε*t^2) * normalizedHS (generator P v) := by
  let ξ := B.cellEnergy hc
  let j := ξ.jcur2 (cellSpin (V.act v) m)
  have hr : ∀ i, Commute (Gate.unitGate d).R
      (auxHom Unit _ (0 : Mat Unit) + siteHom Unit _ (V.T i)) :=
    fun i => Commute.one_left _
  have ha (Y : One d) : HasSum (fun b => ((law ξ β S).mark b:ℂ) *
      (grouped ξ β j).read (sumSpin Y) b) 0 := by
    refine (marked_additive B hc (T:=fun _ => 0) hr v β S hs hv Y).congr_fun fun b => ?_
    have he (n : ℕ) : cellMap d m n (sumSpin Y (m*n)) = sumSpin (cellSpin Y m) n :=
      charge_grouped _
    simp only [grouped,LinearMap.coe_mk,AddHom.coe_mk,he]
    rfl
  obtain ⟨T,C,hT,hC,hm⟩ := Readout.estimates hv hh v (law ξ β S) hk
    (grouped ξ β j) ha (marked_order B hc (T:=fun _ => 0) hr v β S)
  refine ⟨T,C,hT,hC,?_⟩
  intro α _ _ _ s P hP u hu ht
  exact hm P hP u hu ht _ (detects (B.current_symmetry hc (P.rotate u) v) β)

end Cell
end Kpz.ThermalRegister.Response

