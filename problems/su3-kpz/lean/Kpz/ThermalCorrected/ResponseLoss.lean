import Kpz.ThermalCorrected.RotationTraces
import Kpz.ThermalCorrected.ResponseSchwarz

/-!
# Uniform bounds on the traces before extracting their coefficients

Both remainders are bounded by the same function on the disc. The
scalar subtracted from the register trace is independent of the
physical interval and of all the correction terms.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Matrix Complex PowerSeries
open scoped Kronecker Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι α : Type} [Fintype α] [DecidableEq α]
    {F : Cartesian.Family ι (Mat α)} {t : Finset ι} {r m l n s p L : ℕ}
open Cartesian Conjugation

open Kpz.Yangian.Corrected.Symmetric.Rotation
open Metric Ring
variable {K b : ℝ} {z : ℂ}


open Kpz.CurrentBound
open scoped MatrixOrder ComplexOrder

variable {P : Mat α}

def prefactor (s : ℕ) (z : ℂ) := (z^2 * spinScale s) / scalarFactor (cas s) z

def physicalLoss (P : Mat α) (U : F.Intervals t L K p s) (o : ℕ → ℕ)
    (l n : ℕ) (z : ℂ) :=
  contract P (sweepResponse U o l n z) - spin s 2

def tracedLoss (U : F.Intervals t L K p s) (o : ℕ → ℕ) (l n : ℕ) (z : ℂ) :=
  trL (sweepResponse U o l n z) - prefactor s z • Q F.S l n 2

lemma scalar_lower (hs : 0 < s) (hz : ‖z‖ ≤ 1/2) :
    1/2 ≤ ‖scalarFactor (cas s) z‖ := by
  have h : ‖z^2 * cas s‖ ≤ (1/2:ℝ)^2 := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _) (norm_cas hs)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hz _)
  have he := norm_sub_le (scalarFactor (cas s) z) (z^2 * cas s)
  rw [scalarFactor,add_sub_cancel_right,norm_one] at he
  unfold scalarFactor
  linarith

lemma scalar_ne (hs : 0 < s) (hz : ‖z‖ ≤ 1/2) :
    scalarFactor (cas s) z ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le (scalar_lower hs hz))

def traceBudget (L : ℕ) (K a : ℝ) (N : ℕ) :=
  52480 * Family.fieldCost L K ^ 2 * (N:ℝ)^2 *
    Real.exp (16 * growthRate (budget L K) * a * N)

lemma register_zero (α : Type) [Fintype α] [DecidableEq α] (s : ℕ) :
    trL (axis (spin s) α) = 0 := by
  rw [axis,trL_kron,← ntrL_apply,(trace_invariant (Symmetric.vector s)).first,zero_smul]

lemma transfer_zero (hn : ntr P = 1) (s : ℕ) :
    contract P (axis (spin s) α) = spin s 2 := by
  rw [axis,contract_tensor,state_apply,Matrix.mul_one,hn,one_smul]

lemma traced_projection (Y : Cartesian (Mat α)) (s : ℕ) (z : ℂ)
    (V : (PairM (SymIdx 2 s) α)ˣ) (hs : 0 < s) (hz : ‖z‖ ≤ 1/2) :
    trL (discrepancy s (jointAux α s) (jointQ s Y) V z 2) =
      -(scalarFactor (cas s) z •
        (trL (act V (jointAux α s) 2) - prefactor s z • Y 2)) := by
  have he : jointAux α s 2 = axis (spin s) α := rfl
  rw [discrepancy,change,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,trL_add,trL_smul,trL_sub,
    trL_leading,he,register_zero,zero_sub,smul_neg,smul_sub,smul_smul,prefactor,
    mul_div_cancel₀ _ (scalar_ne hs hz)]
  abel

lemma physical_projection {Y : Cartesian (Mat α)} (s : ℕ) (z : ℂ)
    (V : (PairM (SymIdx 2 s) α)ˣ) (h : Invariant (state P) Y) (hn : ntr P = 1) :
    contract P (discrepancy s (jointAux α s) (jointQ s Y) V z 2) =
      -(scalarFactor (cas s) z •
        (contract P (act V (jointAux α s) 2) - spin s 2)) := by
  have he : jointAux α s 2 = axis (spin s) α := rfl
  rw [discrepancy,change,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,map_add,map_smul,map_sub,
    contract_leading h,he,transfer_zero hn,add_zero,← smul_neg,neg_sub]

variable [Nonempty α]
theorem loss_bound (U : F.Intervals t L K p s) (hb : Disc (budget L K) b)
    (h : F.Tested t r) (hw : F.Windows t L K) (hs : 0 < s) (hp : 0 < p)
    (o : ℕ → ℕ) (ho : ∀ j, o j+1 ≤ L) (hl : l ≤ n)
    (hP : 0 ≤ P) (hn : ntr P = 1) (hQ : ∀ i, Commute P (Q F.S l n i))
    {a : ℝ} (ha : a ≤ b/2) (hz : ‖z‖ < a) :
    ‖physicalLoss P U o l n z‖ ≤ traceBudget L K a (n-l)/s ∧
      ‖tracedLoss U o l n z‖ ≤ traceBudget L K a (n-l)/s := by
  have hz' := hz.le.trans ha
  have hz₀ := hb.smaller hz'
  have hz₁ := hz₀.le.trans hb.small
  have hr := U.rotation hb hz₀ h hw hs hp o ho hz' hl
  rw [F.field_eq] at hr
  let V := U.sweepAt hb hz₀ o l n
  let A := discrepancy s (jointAux α s) (jointQ s (Q F.S l n)) V z
  have he : 2 * ‖A 2‖ ≤ traceBudget L K a (n-l)/s := by
    have hd := growthRate_pos (budget L K)
    let N := (↑(n-l:ℕ):ℝ)
    have hu : Real.exp (16 * growthRate (budget L K) * ‖z‖ * N) ≤
        Real.exp (16 * growthRate (budget L K) * a * N) := by gcongr
    have hm := (((norm_le_pi_norm A 2).trans hr).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity))
        (by positivity)))
    unfold traceBudget
    exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by unfold N;ring)
  have hp' := (contract_norm hP hn (A 2))
  have ht := (trace_norm (A 2))
  unfold A at hp' ht
  rw [physical_projection _ _ _ (state_invariant (F.total_cartesian hl) hQ) hn,
    norm_neg,norm_smul] at hp'
  rw [traced_projection _ _ _ _ hs hz₁,norm_neg,norm_smul] at ht
  have hh := scalar_lower hs hz₁
  rw [physicalLoss,tracedLoss,sweep_value U hb hz₀ o hl]
  constructor
  · exact le_trans (by
      linarith only [(mul_le_mul_of_nonneg_right hh
        (norm_nonneg (contract P (act V (jointAux α s) 2) - spin s 2))).trans hp']) he
  · exact le_trans (by
      linarith only [(mul_le_mul_of_nonneg_right hh
        (norm_nonneg (trL (act V (jointAux α s) 2) - prefactor s z • Q F.S l n 2))).trans ht]) he

end Kpz.ThermalTransport.FiniteRow.SpinMoment

