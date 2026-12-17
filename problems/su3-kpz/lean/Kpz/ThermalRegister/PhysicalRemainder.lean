import Kpz.ThermalRegister.PhysicalPairError
import Kpz.ThermalCurrent.OrderedSweep

/-!
# A cubic bound for the unexpanded tail of a register sweep

Keep the exact first and second differences. The first site of a
block acts by an isometry on all later remainders. Its difference
acts once on every later pair, which gives a bound cubic in the
length of the block.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}
    {ι : Type} {L : ι → Mat α} {ε a b c : ℝ} {X Y : Mat α}
    {t C K : ℝ} {A : PairM α (Fin d)} {R : Gate α d} {H : Mat α}

open Kpz.Profile (normalizedHS normalizedHS_nonneg)

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable {W : Obs d n} {q : One d} {j : Fin n}

namespace ResponsePair
variable {U D : PairM α (Fin d)}


lemma sum_triangle {β : Type} [NormedAddCommGroup β] {F : Fin n → Fin n → β}
    (ha : 0 ≤ a) (h : ∀ i j, i ≠ j → ‖F j i‖ ≤ a) (E : Finset (Fin n)) :
    ‖∑ i ∈ E, ∑ j ∈ E ∩ Iio i, F j i‖ ≤ (E.card:ℝ)^2 * a := by
  have hs (i : Fin n) : ‖∑ j ∈ E ∩ Iio i, F j i‖ ≤ (E.card:ℝ) * a := by
    refine (norm_sum_le_of_le _ fun j hj => h i j
      (mem_Iio.mp (mem_inter.mp hj).2).ne').trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_left)) ha
  exact (norm_sum_le_of_le _ fun i _ => hs i).trans_eq
    (by rw [sum_const,nsmul_eq_mul,sq,mul_assoc])

def singles (R : Gate α d) (M : Joint α d n) (i : Fin n) :=
  vertexDelta R i M

def residualSweep (R : Gate α d) (M : Joint α d n) (E : Finset (Fin n)) :=
  OrderedSweep.pass R M E - M - ∑ i ∈ E, singles R M i - OrderedSweep.pairs R (singles R M) E

lemma residual_next (R : Gate α d) (M : Joint α d n) (hi : ∀ j ∈ E, i < j) :
    residualSweep R M (insert i E) =
      (R.Rg i)ᴴ * residualSweep R M E * R.Rg i +
      vertexDelta R i (OrderedSweep.pairs R (singles R M) E) := by
  have hn : i ∉ E := fun h => (hi i h).false
  rw [residualSweep,residualSweep,OrderedSweep.next _ _ hi,OrderedSweep.pairs_next _ _ hi,
    sum_insert hn,show singles R M i = vertexDelta R i M from rfl]
  simp only [vertexDelta_apply,Matrix.mul_sub,Matrix.sub_mul]
  abel

variable [NeZero d] [Nonempty α]

lemma residual_bound (R : Gate α d) (M : Joint α d n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hδ : ∀ (i : Fin n) (Y : Joint α d n), ‖vertexDelta R i Y‖ ≤ a * ‖Y‖)
    (h₂ : ∀ (i j : Fin n), i ≠ j → ‖vertexDelta R j (vertexDelta R i M)‖ ≤ b)
    (E : Finset (Fin n)) :
    ‖residualSweep R M E‖ ≤ (E.card:ℝ)^3 * a * b := by
  induction E using Finset.induction_on_min with
  | empty => simp [residualSweep,OrderedSweep.empty,OrderedSweep.pairs]
  | insert i E hi ih =>
    have hn : i ∉ E := fun h => (hi i h).false
    have hp : ‖OrderedSweep.pairs R (singles R M) E‖ ≤ (E.card:ℝ)^2 * b :=
      sum_triangle (F := fun j k => vertexDelta R j (vertexDelta R k M)) hb h₂ E
    have h₁ : ‖(R.Rg i)ᴴ * residualSweep R M E * R.Rg i‖ ≤ (E.card:ℝ)^3 * a * b := by
      refine (norm_mul_le ..).trans ?_
      rw [norm_unitary (R.Rg_unitary i).1,mul_one]
      refine (norm_mul_le ..).trans ?_
      rw [gate_norm,one_mul]
      exact ih
    rw [residual_next R M hi,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
    refine (norm_add_le ..).trans ((add_le_add h₁ ((hδ i (OrderedSweep.pairs R (singles R M) E)).trans
      (mul_le_mul_of_nonneg_left hp ha))).trans ?_)
    have hc : (E.card:ℝ)^3 + (E.card:ℝ)^2 ≤ (E.card+1:ℝ)^3 := by
      nlinarith [Nat.cast_nonneg (α:=ℝ) E.card]
    exact le_trans (by exact le_of_eq (show (E.card:ℝ)^3 * a * b + a * (E.card^2 * b) =
        ((E.card:ℝ)^3 + (E.card:ℝ)^2) * a * b by ring))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc ha) hb)

end ResponsePair
end Kpz.ThermalRegister.Response

