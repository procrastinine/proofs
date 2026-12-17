import Kpz.ThermalRegister.CutBoxTail
import Kpz.ThermalRegister.CutBoxWindow

/-!
# Localizing the unnormalized cut expectation

Take the free-chain partition function as a common normalization even
for cut expectations. With this convention the error in replacing the
insertion by a local one is controlled directly by the product of
two thermal norms on the central interval.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Train

variable [NeZero d] {η : Bond d} (T : Train η R) (W : Train η S)

variable [Nonempty α] (β : ℝ) {B q : ℝ}

def numerator (n : ℕ) (A : Joint α d (edges n+1)) :=
  gibbs (free η α (edges n)) β (A * T.boxInsertion β n (edges n))

lemma numerator_eq (n : ℕ) (A : Joint α d (edges n+1)) :
    T.numerator β n A =
      gibbs (free η α (edges n)) β (relative (free η α (edges n)) (T.centre n) β) *
        gibbs (T.centre n) β A := by
  have hk := partition_ne_zero _ β (T.centre_herm n)
  rw [numerator,boxInsertion_full,Auxiliary.normalizer,gibbs,gibbs,
    ← Matrix.mul_assoc A _ (weight _ (-β)),← Matrix.mul_assoc (weight _ β) _ (weight _ (-β)),
    Matrix.trace_mul_comm _ (weight _ (-β)),← Matrix.mul_assoc,weight_neg_mul,Matrix.one_mul,
    Matrix.trace_mul_comm]
  have hf := partition_ne_zero (free η α (edges n)) β (free_herm _)
  field_simp

lemma numerator_one (n : ℕ) :
    T.numerator β n 1 =
      gibbs (free η α (edges n)) β (relative (free η α (edges n)) (T.centre n) β) := by
  rw [numerator_eq,gibbs_one _ _ (T.centre_herm _),mul_one]

lemma numerator_scale (n : ℕ) :
    gibbs (T.centre n) β (relative (T.centre n) (free η α (edges n)) β) *
      T.numerator β n 1 = 1 := by
  have hk := partition_ne_zero _ β (T.centre_herm n)
  have hf := partition_ne_zero (free η α (edges n)) β (free_herm _)
  rw [numerator_one,Auxiliary.normalizer,Auxiliary.normalizer]
  field_simp

lemma FixedEnds.numerator_local {T : Train η R} (h : T.FixedEnds) (hB : T.B ≤ B)
    (hq : 2 ≤ q) (hl : 1 ≤ l) (hn : l ≤ n) (X Y : Joint α d (edges l+1)) :
    ‖T.numerator β n (boxPad l n (Xᴴ * Y)) -
      gibbs (free η α (edges n)) β (boxPad l n (Xᴴ * (Y * T.boxInsertion β l l)))‖ ≤
      tailPrice η β B q * correctionBound η (β/2)^8 * (1/q)^l *
        thermal η β X * thermal η β Y := by
  rw [numerator,← Matrix.mul_assoc Xᴴ Y,boxPad_mul hn (Xᴴ * Y),
    h.boxPad_insertion β hn (by omega),← gibbs_sub,← Matrix.mul_sub,boxPad_mul hn,
    boxPad_star,Matrix.mul_assoc]
  have hp : 0 < q := by linarith
  have ht := tailPrice_pos η β B q hp
  have hh := thermal_nonneg η β X
  have hv := thermal_nonneg η β Y
  have he := thermalNorm_right (free η α (edges n)) β (boxPad l n Y)
    (T.boxInsertion β n (edges n)-T.boxInsertion β n l) (free_herm _)
  refine (thermalNorm_pair _ _ _ _ (free_herm _)).trans ((mul_le_mul
    (thermal_pad η β (boxFits hn) X) (he.trans (mul_le_mul (h.box_tail β hB hq hl hn)
    (thermal_pad η β (boxFits hn) Y) (thermal_nonneg _ _ _) (by positivity)))
    (thermalNorm_nonneg _ _ _) (by positivity)).trans ?_)
  exact le_of_eq (by ring)

end Train
end Kpz.ThermalTransport
