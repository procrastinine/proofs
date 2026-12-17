import Kpz.ThermalCurrent.SpinInput
import Kpz.ThermalCurrent.FreeMean

/-!
# Cutting a joint register correlation at two block boundaries

The incoming register has the tracial state. Invariance removes a
common prefix exactly. At the other end only the transmitted spin
has to be retained, even if the observation inside the block involves
a second copy of the cut.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.ThermalState.Block

variable [NeZero d] [Nonempty α] {η : Bond d} {β : ℝ}
  {R : Gate α d} {Q : Matrix α α ℂ} {v : Fin N → ℝ}

variable {l m r j : ℕ}

variable (R Q) (X : Joint α d n) (Y : Joint α d n)

omit [Nonempty α] in
theorem extend_pair :
    (extendLeft R (m+n) m X)ᴴ * extendLeft R (m+n) m Y =
      extendLeft R (m+n) m (Xᴴ * Y) := by
  rw [extendLeft_eq, extendLeft_eq, extendLeft_eq, pad_mul _ _ le_rfl,
    pad_star, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (R.Uk _) (R.Uk _)ᴴ, (R.Uk_unitary _).2, Matrix.one_mul]

theorem extend_register (hj : j ≤ n) :
    extendLeft R (m+n) m (prefixRegister R Q n j) =
      prefixRegister R Q (m+n) (m+j) := by
  rw [prefixRegister_eq_pad R Q hj, extendLeft_eq, pad_nested_joint le_rfl (by omega),
    add_zero, ← extendLeft_eq, registerSweep, extendLeft_full R _ (by omega), pad_aux]
  rfl

theorem prefix_pad (hj : j ≤ n) :
    prefixRegister R Q (n+m) j = pad (n+m) 0 (prefixRegister R Q n j) := by
  rw [prefixRegister_eq_pad R Q hj, prefixRegister_eq_pad R Q (by omega),
    pad_nested_joint (by omega) (by omega), zero_add]

omit [NeZero d] [Nonempty α] in
theorem prefix_full :
    prefixRegister R Q n n = registerSweep R Q n := by
  rw [prefixRegister, R.Uk_eq_Ug]
  rfl

/-- Joint pairing as a functional of the physical density. -/
def probe (X Y : Joint α d n) : Obs d n →ₗ[ℂ] ℂ where
  toFun P := ntr (P * ptrA (Xᴴ * Y))
  map_add' _ _ := by rw [Matrix.add_mul, ntr_add]
  map_smul' _ _ := by rw [smul_mul_assoc, ntr_smul, RingHom.id_apply, smul_eq_mul]

omit [Nonempty α] [NeZero d] in
theorem probe_eq (P : Obs d n) :
    probe X Y P = ntr (contract P (Xᴴ * Y)) := (contract_ntr _ _).symm

omit [Nonempty α] in
theorem probe_front (P : Obs d n) {D : Obs d m} (hD : ntr D = 1) :
    probe (pad (n+m) 0 X) (pad (n+m) 0 Y) (tensor P D) = probe X Y P := by
  rw [probe_eq, ← pad_star, ← pad_mul _ _ (by omega : 0+n ≤ n+m),
    contract_front P D _ hD, probe_eq]

variable {R Q}

theorem Rotates.erase (h : Rotates R A V) (S : LaxData.Sectors A.T)
    {P : Obs d m} (hp : SpinInvariant V P) (hn : ntr P = 1) (D : Obs d n) :
    probe (extendLeft R (m+n) m X) (extendLeft R (m+n) m Y) (tensor P D) =
      probe X Y D := by
  rw [probe_eq, extend_pair, contract_extend, h.trace S hp hn, probe_eq]

theorem probe_past (R : Gate α d) (Q : Matrix α α ℂ) (P : Obs d n) {D : Obs d m}
    (hD : ntr D = 1) (hj : j ≤ n) :
    probe (pad (n+m) 0 X) (prefixRegister R Q (n+m) j) (tensor P D) =
      probe X (prefixRegister R Q n j) P := by
  rw [prefix_pad R Q hj, probe_front _ _ _ hD]

/-- Integrate out a suffix after the support of the first insertion. -/
theorem probe_suffix (R : Gate α d) (Q : Matrix α α ℂ) (P : Obs d n) (D : Obs d m)
    (hj : j ≤ m) :
    probe (pad (n+m) 0 X) (prefixRegister R Q (n+m) (n+j)) (tensor P D) =
      probe X (registerSweep R (contract (marginal 0 j D) (registerSweep R Q j)) n) P := by
  rw [probe_eq, ← extend_register R Q hj, extendLeft_eq,
    ← pad_prefix R (by omega : n ≤ n+m), ← pad_star, ← pad_star,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← pad_mul _ _ (by omega : 0+n ≤ n+m),
    contract_parts, prefixRegister_eq_pad R Q hj, contract_marginal, probe_eq, registerSweep]
  simp only [registerSweep, Matrix.mul_assoc]

theorem SpinInput.after (B : SpinInput η V v A R) (P : Obs d n) {D : Obs d m}
    (hi : SpinInvariant V D) (hj : j ≤ m) :
    probe (pad (n+m) 0 X) (prefixRegister R (A.act v) (n+m) (n+j)) (tensor P D) =
      probe X (registerSweep R (A.act v) n) P *
        transmission R (A.act v) j (marginal 0 j D) := by
  rw [probe_suffix _ _ _ _ _ hj, B.rot.transmit B.sec B.coef.ne'
    (hi.marginal (by omega)) B.nonzero, probe_eq, probe_eq]
  simp only [registerSweep, map_smul, mul_smul_comm, smul_mul_assoc, ntr_smul]
  rw [mul_comm]

theorem Rotates.before (h : Rotates R A V) (S : LaxData.Sectors A.T)
    {P : Obs d n} (hp : SpinInvariant V P) (hn : ntr P = 1) (D Y : Obs d m)
    (hq : ntr Q = 0) (hj : j ≤ n) :
    probe (siteHom α _ (back n m Y)) (prefixRegister R Q (n+m) j) (tensor P D) = 0 := by
  change ntr (tensor P D * ptrA ((siteHom α _ (back n m Y))ᴴ * _)) = _
  rw [prefix_pad R Q hj, conjTranspose_siteHom, Kpz.Rows.Finite.ptrA_siteHom_mul,
    ptrA_pad, back, ← Kpz.Experiment.pad_adjoint,
    (commute_parts _ _).symm.eq, tensor_front_back, h.prefix_trace S hp hn _ hj,
    hq, zero_mul]

theorem probe_bound {P : Obs d n} (hp : 0 ≤ P) (hn : ntr P = 1) :
    ‖probe X Y P‖ ≤ ‖X‖ * ‖Y‖ := by
  have h := (state_estimate hp hn (ptrA (Xᴴ * Y))).trans (norm_ptrA _)
  exact h.trans ((norm_mul_le ..).trans_eq (by rw [Matrix.l2_opNorm_conjTranspose]))

theorem prefix_bound (R : Gate α d) (Q : Matrix α α ℂ) (r k : ℕ) :
    ‖prefixRegister R Q r k‖ ≤ ‖Q‖ := by
  unfold prefixRegister
  refine (norm_mul_le ..).trans ?_
  rw [norm_unitary (R.Uk_unitary _).1, mul_one]
  refine (norm_mul_le ..).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose, norm_unitary (R.Uk_unitary _).1, one_mul]
  exact norm_register _

end Kpz.ThermalCurrent
