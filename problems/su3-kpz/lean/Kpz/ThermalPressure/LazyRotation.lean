import Kpz.ThermalPressure.LazyLinear

/-!
# Covariance of the shift, iteration, and register expectation
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open scoped InnerProductSpace

namespace HalfLine
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

variable {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d} {T : Train η R}

variable {r m : ℕ} {A Y : Joint α d (edges n+1)}
variable {X Z : Joint α d (edges n+1)} {B : ℝ}

variable {V : CutSeries α d} {M D L q ε : ℝ}

open Kpz.Profile (normalizedHS normalizedHS_nonneg normalizedHS_sq)

open Kpz.Yangian.Mixed Kpz.ThermalCurrent.Reach Block

variable {N : ℕ} {A : Fin N → Matrix α α ℂ} {P : Fin N → One d} {U : ℝ}

variable {Q : Mat α} {q : One d}

omit [Nonempty α] in
lemma advance_charge (hr : Commute R.R (pair Q q)) (n : ℕ) :
    advanceMap R n (pair Q (sumSpin q (edges n+1))) = pair Q (sumSpin q (edges n+1)) := by
  have hf : advance d (edges n) (sumSpin q (edges n+1)) = sumSpin q (edges n+1) := by
    simp only [sumSpin,map_sum,advance_local]
    exact Equiv.sum_comp (Equiv.addRight (1:Fin (edges n+1))) (fun i => loc i q)
  have he : advanceJoint α d (edges n) (pair Q (sumSpin q (edges n+1))) =
      pair Q (sumSpin q (edges n+1)) := by
    rw [Mixed.pair,map_add,advance_site,hf,← thA_aux (cutIndex n),advance_thA,
      thA_aux,thA_aux]
  have hh := on_vertex Q q (cutIndex n) R.R
  rw [ad_eq_zero hr.symm.eq,map_zero,ad_apply,sub_eq_zero] at hh
  change turnBy (R.Rg (cutIndex n))ᴴ
    (advanceJoint α d (edges n) (pair Q (sumSpin q (edges n+1)))) = _
  rw [he,turnBy,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [show pair Q (sumSpin q (edges n+1)) * R.Rg (cutIndex n) =
      R.Rg (cutIndex n) * pair Q (sumSpin q (edges n+1)) from hh,
    ← Matrix.mul_assoc,(R.Rg_unitary _).1,Matrix.one_mul]

omit [Nonempty α] in
lemma advance_ad (hr : Commute R.R (pair Q q)) (X : Joint α d (edges n+1)) :
    advanceCut R n (adM (pair Q (sumSpin q (edges n+1))) X) =
      adM (pair Q (sumSpin q (edges n+1))) (advanceCut R n X) := by
  change advanceMap R n (adM (pair Q (sumSpin q (edges n+1))) X) =
    adM (pair Q (sumSpin q (edges n+1))) (advanceMap R n X)
  rw [ad_apply,ad_apply,map_sub,map_mul,map_mul,advance_charge hr]

lemma step_ad (h : T.FixedEnds) (hc : ConservedRotations η R P A)
    (hg : AdjointGap R A U) (i : Fin N) (β : ℝ) (r : ℕ) (X : Joint α d (edges n+1)) :
    step T β n r (adM (pair (A i) (sumSpin (P i) (edges n+1))) X) =
      adM (pair (A i) (sumSpin (P i) (edges n+1))) (step T β n r X) := by
  rw [step,step,← project_ad _ _ (centre_rotates h hc hg i n),halfSum,halfSum,
    advance_ad (R:=R) (Q:=A i) (q:=P i) (hc.rotates i),map_smul,map_add]

omit [Nonempty α] [NeZero d] in
lemma initial_ad (Q Z : Mat α) (q : One d) (n : ℕ) :
    Train.register d (adM Q Z) n =
      adM (pair Q (sumSpin q (edges n+1))) (Train.register d Z n) := by
  simp only [Train.register,Mixed.pair,ad_apply,map_sub,map_mul,Matrix.add_mul,
    Matrix.mul_add,aux_site_comm,add_sub_add_right_eq_sub]

theorem iterate_ad (h : T.FixedEnds) (hc : ConservedRotations η R P A)
    (hg : AdjointGap R A U) (i : Fin N) (β : ℝ) (Z : Mat α) (r j n : ℕ) :
    iterateCut T β (adM (A i) Z) r j n =
      adM (pair (A i) (sumSpin (P i) (edges n+1))) (iterateCut T β Z r j n) := by
  induction j with
  | zero => exact initial_ad _ _ _ _
  | succ j ih =>
    simp only [iterate_step,advanceStep,ih,step_ad h hc hg]

lemma split_acts (hq : η.Conserves q) (n : ℕ) :
    Commute (splitEnergy η n) (sumSpin q (edges n+1)) := by
  have he (b : Bool) : Commute (halfEnergy η b n) (sumSpin q (edges n+1)) :=
    Commute.sum_left _ _ _ fun j _ => η.bondF_comm_total hq _ _ _
  exact (he false).add_left (he true)

omit [Nonempty α] in
lemma register_contract (η : Bond d) (β : ℝ) (X : Joint α d (edges n+1)) :
    registerMean η β X =
      contract ((ntr (ThermalState.weight (splitEnergy η n) β))⁻¹ •
        ThermalState.weight (splitEnergy η n) β) X := by
  ext i j
  rw [registerMean,Matrix.of_apply,Auxiliary.gibbs_ntr,contract_apply,Matrix.smul_mul,
    ntr_smul,div_eq_inv_mul]

omit [Nonempty α] in
lemma register_ad (hq : η.Conserves q) (Q : Mat α) (β : ℝ)
    (X : Joint α d (edges n+1)) :
    registerMean η β (adM (pair Q (sumSpin q (edges n+1))) X) =
      adM Q (registerMean η β X) := by
  rw [register_contract,register_contract]
  exact contract_ad _ _ Q ((commute_weight _ _ (split_acts hq n)).smul_left _)

end HalfLine

end Kpz.ThermalPressure

