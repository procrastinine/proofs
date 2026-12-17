import Kpz.ThermalRegister.CellMarks

/-!
# The overlap on blocked higher flows

Grouping the microscopic ordered pairs produces both a sum over
distinct cells and a sum within cells. Only terms crossing a cut
between independent portions have to vanish in the marked identity.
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

variable {ξ : Bond (d^m)} {R : Gate α d} {T : Fin N → Mat α}

omit [NeZero d] [NeZero m] in
def order (V : Rep G (Fin d)) (q : One d) (m n : ℕ) :=
  cellMap d m n (Kpz.Yangian.ordered V q (m*n))

omit [NeZero d] [NeZero m] in
def crossingTerm (V : Rep G (Fin d)) (q : One d) (m n k : ℕ) :=
  -Complex.I • ∑ a, tensor (sumSpin (cellSpin (adM (V.T a) q) m) n)
    (sumSpin (cellSpin (V.T a) m) k)

omit [NeZero m] in
lemma split_order (V : Rep G (Fin d)) (q : One d) (m n k : ℕ) :
    order V q m (n+k) = front n k (order V q m n) + back n k (order V q m k) +
      crossingTerm V q m n k := by
  have ho (r : ℕ) : order V q m r =
      -Complex.I • ∑ a, pairSum (cellSpin (adM (V.T a) q) m) (cellSpin (V.T a) m) r +
        sumSpin (insideOrder V q m) r := ordered_grouped V q m r
  rw [ho,ho,ho,crossingTerm,split_spin]
  simp only [split_pair,sum_add_distrib,map_smul,map_add,map_sum,smul_add]
  abel

omit [NeZero m] in
lemma order_bound (V : Rep G (Fin d)) (q : One d) (m n : ℕ) :
    ‖order V q m n‖ ≤ orderedCost V q * (m:ℝ)^2 * (n:ℝ)^2 := by
  rw [order,cellMap,Matrix.coe_reindexAlgEquiv,reindex_norm]
  exact (ordered_norm V q (m*n)).trans_eq (by rw [Nat.cast_mul,mul_pow,mul_assoc])

omit [NeZero m] in
lemma detached (q : One d)
    (h : ConservedRotations ξ (cellGate R m) (fun i => cellSpin (V.T i) m) T) :
    Detached ξ (cellGate R m) (crossingTerm V q m) := by
  intro n k P Q hp hq
  constructor
  · intro X
    rw [crossingTerm,Matrix.mul_smul,Matrix.mul_smul,ntr_smul,
      Finset.mul_sum,Finset.mul_sum,ntr_sum]
    suffices hh : ∀ a, ntr (tensor P Q * (front n k X *
        tensor (sumSpin (cellSpin (adM (V.T a) q) m) n)
          (sumSpin (cellSpin (V.T a) m) k))) = 0 by simp only [hh,sum_const_zero,mul_zero]
    intro a
    have hz : CurrentSymmetry ξ (cellSpin (V.T a) m) (cellGate R m) := by
      simpa only [V.act_single] using
        h.current ((CommutatorDirection.of_act V (Pi.single a 1)).cell m)
    rw [tensor_eq (sumSpin _ _),← Matrix.mul_assoc (front _ _ X),← front_mul,
      tensor_front_back,show sumSpin (cellSpin (V.T a) m) k = ∑ i, loc i (cellSpin (V.T a) m) by rfl,Finset.mul_sum,ntr_sum,
      Finset.sum_eq_zero (fun i _ => hq.loc_zero hz i),mul_zero]
  · intro Y
    rw [crossingTerm,Matrix.mul_smul,Matrix.mul_smul,ntr_smul,
      Finset.mul_sum,Finset.mul_sum,ntr_sum]
    suffices hh : ∀ a, ntr (tensor P Q * (back n k Y *
        tensor (sumSpin (cellSpin (adM (V.T a) q) m) n)
          (sumSpin (cellSpin (V.T a) m) k))) = 0 by simp only [hh,sum_const_zero,mul_zero]
    intro a
    have hz : CommutatorDirection V.T (adM (V.T a) q) := by
      refine ⟨1,one_ne_zero,fun i => if i=a then q else 0,?_⟩
      simp [apply_ite (adM _)]
    rw [tensor_eq (sumSpin _ _),← Matrix.mul_assoc (back _ _ Y),
      (commute_parts _ _).symm.eq,Matrix.mul_assoc (front _ _ _),← back_mul,tensor_front_back,
      show sumSpin (cellSpin (adM (V.T a) q) m) n = ∑ i, loc i (cellSpin (adM (V.T a) q) m) by rfl,Finset.mul_sum,ntr_sum,
      Finset.sum_eq_zero (fun i _ => hp.loc_zero (h.current (hz.cell m)) i),zero_mul]

variable (B : RationalSquare V) {c : Flows} (hc : Periodic.width c + 1 ≤ m)
    (hr : ∀ i, Commute R.R (auxHom α _ (T i) + siteHom α _ (V.T i)))
    (v : Fin N → ℝ) (β : ℝ) (S : Scale (Z (B.cellEnergy hc) β))

include hr

theorem marked_order :
    HasSum (fun b => ((law (B.cellEnergy hc) β S).mark b:ℂ) *
      markedPair (B.cellEnergy hc) β ((B.cellEnergy hc).jcur2 (cellSpin (V.act v) m))
        (order V (V.act v) m) b)
      (Kpz.ThermalHierarchy.overlap (B.moment v) G.Cadj c β:ℂ) :=
  sum_of_split (B.current_symmetry hc hr v) β S (split_order V (V.act v) m)
    (detached (V.act v) (ConservedRotations.cell (B.cell_basis hc) hr))
    (order_bound V (V.act v) m) (B.cell_conservation hc v) (B.openOrdered_limit hc v β)

theorem marked_additive (hs : SingleSpin V) (hv : 0 < V.cT) (Y : One d) :
    HasSum (fun b => ((law (B.cellEnergy hc) β S).mark b:ℂ) *
      markedPair (B.cellEnergy hc) β ((B.cellEnergy hc).jcur2 (cellSpin (V.act v) m))
        (sumSpin (cellSpin Y m)) b) 0 := by
  refine sum_of_split (B.current_symmetry hc hr v) β S (D:=fun _ _ => 0)
    (fun n k => by rw [split_spin,add_zero]) ?_ (spin_norm _) (B.cell_conservation hc v) ?_
  · intro n k P Q _ _
    simp [ntr]
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
      (additive_zero B hc hs hv β n v Y).symm)

end Cell
end Kpz.ThermalRegister.Response

