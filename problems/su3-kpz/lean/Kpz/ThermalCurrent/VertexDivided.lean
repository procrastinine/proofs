import Kpz.ThermalCurrent.VertexRegular

/-!
# The divided difference of a polynomial in an operator

In a commutator with a polynomial, a single commutator with its
argument can be taken either before or after applying the divided
difference. This lets a local gain from a fresh input combine with
the gain from tracing the output, even for high-degree gates.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Sparse

variable {τ : Type} [Fintype τ] [DecidableEq τ]
    {T : Fin N → Matrix τ τ ℂ} {X Y Z : Matrix τ τ ℂ}
    {D M g B : ℝ} {c : ℕ → ℂ} {L : ℕ}

def dividedPower (Z : Matrix τ τ ℂ) (j : ℕ) (Y : Matrix τ τ ℂ) :=
  ∑ a ∈ range j, Z^a * Y * Z^(j-1-a)

def divided (Z : Matrix τ τ ℂ) (c : ℕ → ℂ) (L : ℕ) (Y : Matrix τ τ ℂ) :=
  ∑ j ∈ range (L+1), c j • dividedPower Z j Y

theorem dividedPower_succ (Z : Matrix τ τ ℂ) (j : ℕ) (Y : Matrix τ τ ℂ) :
    dividedPower Z (j+1) Y = Z^j * Y + dividedPower Z j Y * Z := by
  rw [dividedPower,dividedPower,Finset.sum_range_succ,Finset.sum_mul,add_comm (_ : Matrix τ τ ℂ)]
  simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,Matrix.mul_one]
  refine congrArg (Z^j * Y + ·) (Finset.sum_congr rfl fun a ha => ?_)
  have hl := mem_range.mp ha
  rw [Matrix.mul_assoc (Z^a * Y),← pow_succ,show j-1-a+1 = j-a by omega]

theorem comm_power (Z Y : Matrix τ τ ℂ) (j : ℕ) :
    adM (Z^j) Y = dividedPower Z j (adM Z Y) := by
  induction j with
  | zero => simp [dividedPower,ad_apply]
  | succ j ih =>
    rw [dividedPower_succ,← ih,pow_succ,ad_skew,ad_mul,ad_skew Y Z,ad_skew Y (Z^j),
      Matrix.neg_mul,Matrix.mul_neg,neg_add,neg_neg,neg_neg,add_comm]

theorem comm_dividedPower (Z Y : Matrix τ τ ℂ) (j : ℕ) :
    adM Z (dividedPower Z j Y) = dividedPower Z j (adM Z Y) := by
  induction j with
  | zero => simp [dividedPower]
  | succ j ih =>
    rw [dividedPower_succ,map_add,ad_mul,ad_mul,ih,ad_eq_zero (Commute.refl Z).eq,
      ad_eq_zero ((Commute.refl Z).pow_right j).eq,Matrix.zero_mul,Matrix.mul_zero,
      zero_add,add_zero,dividedPower_succ]

theorem comm_polynomial (he : X = ∑ j ∈ range (L+1), c j • Z^j) (Y : Matrix τ τ ℂ) :
    adM X Y = divided Z c L (adM Z Y) := by
  rw [he,ad_skew,map_sum,← Finset.sum_neg_distrib,divided]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,ad_skew,smul_neg,neg_neg,comm_power]

theorem divided_comm (he : X = ∑ j ∈ range (L+1), c j • Z^j) (Y : Matrix τ τ ℂ) :
    adM X Y = adM Z (divided Z c L Y) := by
  rw [comm_polynomial he]
  simp only [divided, map_sum, map_smul, comm_dividedPower]

end Sparse
end Kpz.ThermalCurrent
