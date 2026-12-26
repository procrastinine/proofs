import Kpz.ThermalFlow.CellKernel

/-!
# Absorption times under grouping

On an unweighted cell each direction of the sweep gives a power of the
transfer of a single site. The reverse direction belongs to the gate at
the opposite rapidity. A common supersolution for the two gates on a
single site also works for a cell of any positive length.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.ThermalRegister
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker InnerProductSpace

namespace Kpz.ThermalFlow

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d N n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting N d}
    {A : Rep S.𝔤 α} {Sec : LaxData.Sectors A.T} {R : Gate α d}
    {g : Fin (Sec.k+1) → ℕ} {D : Fin (Sec.k+1) → ℝ}
    {m L : ℕ} [NeZero m] {ξ : Bond (d ^ m)} {β : ℝ}

open Kpz.Yangian.Cells Kpz.Rows.Finite Kpz.Singlet Kpz.Experiment

private lemma tensor_unit (k l : ℕ) :
    tensor (1 : Obs d k) (1 : Obs d l) = 1 := by
  rw [tensor,pad_identity (by omega),pad_identity le_rfl,Matrix.one_mul]

lemma transfer_power (R : Gate α d) (n : ℕ) :
    transfer (R.Ug (r:=n)) 1 = transfer (R.Ug (r:=1)) 1 ^ n := by
  induction n with
  | zero =>
    refine LinearMap.ext fun F => ?_
    rw [← R.Uk_eq_Ug,Gate.Uk,transfer_one,pow_zero]
    rfl
  | succ n ih =>
    refine LinearMap.ext fun F => ?_
    rw [← tensor_unit n 1,transfer_compose,ih,pow_succ']
    rfl

lemma transfer_power_rev (R R' : Gate α d) (hk : R.Rᴴ = -R'.R) (n : ℕ) :
    transfer (R.Ug (r:=n))ᴴ 1 = transfer (R'.Ug (r:=1)) 1 ^ n := by
  have he : (R.Ug (r:=1))ᴴ = -R'.Ug (r:=1) := by
    rw [R.Ug_one,R'.Ug_one,Gate.Rg,Gate.Rg,← thA_conjTranspose,hk,map_neg]
  have hs : transfer (R.Ug (r:=1))ᴴ 1 = transfer (R'.Ug (r:=1)) 1 := by
    rw [he]
    refine LinearMap.ext fun F => LinearMap.ext fun X => ?_
    simp only [transfer_apply,vcj_apply,vadj_apply,conjTranspose_neg,Matrix.neg_mul,
      Matrix.mul_neg,neg_neg]
  induction n with
  | zero =>
    refine LinearMap.ext fun F => ?_
    rw [← R.Uk_eq_Ug,Gate.Uk,conjTranspose_one,transfer_one,pow_zero]
    rfl
  | succ n ih =>
    refine LinearMap.ext fun F => ?_
    rw [← tensor_unit n 1,transfer_reverse_compose,ih,hs,pow_succ]
    rfl

omit [NeZero m] in
theorem tracial_reverse {R' : Gate α d} (hs : SymmetricBlocks A ξ β (cellGate R m))
    (hs' : SymmetricBlocks A ξ β (cellGate R' m)) (hk : R.Rᴴ = -R'.R) :
    reverseKernel (A:=A) ξ β (cellGate R m) Sec 0 =
      stepKernel (A:=A) ξ β (cellGate R' m) Sec 0 := by
  have ht : transfer ((cellGate R m).Ug (r:=1))ᴴ (state ξ β 0) =
      transfer ((cellGate R' m).Ug (r:=1)) (state ξ β 0) := by
    rw [ug_cellGate,ug_cellGate,← extend_star _ (fun _ => (conjTranspose_reindex ..).symm),
      state_singleton,transfer_cells,transfer_cells,transfer_power_rev R R' hk (m*1),
      transfer_power R' (m*1)]
  funext i j
  unfold reverseKernel stepKernel killed
  let f (l : Fin (Sec.k+1)) := if j = l then (1:ℝ) else 0
  have he := congrArg (fun T : Module.End ℂ (Module.End ℂ (Mat α)) =>
    T (sectorTest Sec f)) ht
  rw [(hs.single 0).inverse.action,(hs'.single 0).action] at he
  have h := congrFun (sectorTest_injective Sec he) i
  simp only [run,f,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true] at h
  rw [h]

private lemma run_power {ι : Type} [Fintype ι] (p : ι → ι → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) {f : ι → ℝ} (hf : run p f ≤ f) :
    ∀ n : ℕ, 1 ≤ n → (run p)^[n] f ≤ run p f := by
  have h (k : ℕ) : (run p)^[k] f ≤ f := by
    induction k with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans (fun i => sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (ih j) (hp i j)) hf
  rintro (_|n) hn
  · omega
  rw [Function.iterate_succ_apply']
  exact fun i => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h n j) (hp i j)

omit [NeZero m] in
theorem powered_run (hr : Rotates R A S.V) (hs : SymmetricBlocks A ξ β (cellGate R m))
    {f : Fin (Sec.k+1) → ℝ} (hf : f 0 = 0) :
    run (stepKernel (A:=A) ξ β (cellGate R m) Sec 0) f =
      (run (killed (A:=A) Sec (R.Ug (r:=1)) 1))^[m] f := by
  let p := killed (A:=A) Sec (R.Ug (r:=1)) 1
  have h : Symmetric A (R.Ug (r:=1)) 1 :=
    sweep_symmetric hr (fun _ => Commute.one_left _) zero_le_one ntr_one
  have hz : ∀ k : ℕ, (run p)^[k] f 0 = 0 := by
    rintro (_|k)
    · exact hf
    rw [Function.iterate_succ_apply']
    exact h.kill_zero _
  have hp (k : ℕ) :
      (transfer (R.Ug (r:=1)) 1 ^ k) (sectorTest Sec f) =
        sectorTest Sec ((run p)^[k] f) := by
    induction k with
    | zero => rw [pow_zero]; rfl
    | succ k ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,h.kill (hz k),Function.iterate_succ_apply']
  apply sectorTest_injective Sec
  unfold stepKernel
  rw [← (hs.single 0).kill hf,ug_cellGate,state_singleton,transfer_cells,transfer_power]
  simpa using hp (m*1)

private lemma step_time {t : Fin (Sec.k+1) → ℝ} (hr : Rotates R A S.V)
    (hs : SymmetricBlocks A ξ β (cellGate R m)) (hz : t 0 = 0) (hp : ∀ i, 0 ≤ t i)
    (ht : ∀ i, i ≠ 0 → 1 + ∑ j, LaxData.pjl R.R (Sec.P i) (Sec.P j) * t j ≤ t i) :
    (∀ i, 1 ≤ if i = 0 then 1 else t i) ∧
      ∀ i, 1 + ∑ j, stepKernel (A:=A) ξ β (cellGate R m) Sec 0 i j *
        (if j = 0 then 1 else t j) ≤ if i = 0 then 1 else t i := by
  let f (i : Fin (Sec.k+1)) := if i = 0 then 1 else t i
  let p := killed (A:=A) Sec (R.Ug (r:=1)) 1
  have hn (i j) : 0 ≤ p i j := killed_nonneg zero_le_one i j
  have hh (i) : 1 + run p t i ≤ f i := by
    by_cases hi : i = 0
    · simp [hi,f,run,p,killed_zero R.Ug_unitary.1]
    simpa only [p,run,killed,kernel_singleton Sec hr,ite_mul,zero_mul,hz,
      f,ite_eq_right hi,show ∀ j, (if j = 0 then 0 else LaxData.pjl R.R (Sec.P i) (Sec.P j) * t j)
        = LaxData.pjl R.R (Sec.P i) (Sec.P j) * t j from by
          intro j; by_cases hj : j = 0 <;> simp [hj,hz]] using ht i hi
  have ht' : run p t ≤ t := by
    intro i
    by_cases hi : i = 0
    · simp [hi,hz,run,p,killed_zero R.Ug_unitary.1]
    have he := hh i
    rw [show f i = t i by simp [f,hi]] at he
    linarith
  have hle := run_power p hn ht' m (NeZero.pos m)
  rw [← powered_run hr hs hz] at hle
  refine ⟨fun i => (le_add_of_nonneg_right (sum_nonneg fun j _ =>
    mul_nonneg (hn i j) (hp j))).trans (hh i),fun i => ?_⟩
  refine le_trans ?_ ((add_le_add le_rfl (hle i)).trans (hh i))
  exact add_le_add le_rfl (sum_le_sum fun j _ => by
    by_cases hj : j = 0 <;> simp [hj,stepKernel,killed])

/-- A common supersolution for a gate and for its reversal gives one for the two sweeps of a
cell. -/
theorem cell_time {R' : Gate α d} {M : ℝ} (hr : Rotates R A S.V) (hr' : Rotates R' A S.V)
    (hs : SymmetricBlocks A ξ β (cellGate R m)) (hs' : SymmetricBlocks A ξ β (cellGate R' m))
    (hk : R.Rᴴ = -R'.R) (hM : AbsorbsBoth (A:=A) Sec R R' M) :
    ∃ f : Fin (Sec.k+1) → ℝ, (∀ i, 1 ≤ f i) ∧ (∀ i, f i ≤ M) ∧
      (∀ i, 1 + ∑ j, stepKernel (A:=A) ξ β (cellGate R m) Sec 0 i j * f j ≤ f i) ∧
      ∀ i, 1 + ∑ j, reverseKernel (A:=A) ξ β (cellGate R m) Sec 0 i j * f j ≤ f i := by
  obtain ⟨hM,t,hz,hp,ht,ht',hb⟩ := hM
  obtain ⟨h₁,h₂⟩ := step_time (m:=m) hr hs hz hp ht
  refine ⟨_,h₁,fun i => ?_,h₂,?_⟩
  · split_ifs
    · exact hM
    exact hb i
  rw [tracial_reverse hs hs' hk]
  exact (step_time hr' hs' hz hp ht').2

end Kpz.ThermalFlow
