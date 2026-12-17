import Kpz.ThermalCurrent.VertexQuadraticStrict

/-!
# Contraction by a succession of singleton blocks

On the traceless subspace the Hilbert–Schmidt norm decreases
geometrically at each fresh spin. Returning to the operator norm
costs a factor depending only on the fixed auxiliary space.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable (P : Quadratic V α s h)


open Kpz.ThermalRegister Kpz.ThermalRegister.Casimir

variable {M : Fin N → Mat α}

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

variable [NeZero d] {η : Bond d} {β u : ℝ}

open Kpz.Profile.Scatter.Gap Kpz.ThermalState.Block.Segment
open Filter Topology
namespace Mixing

variable [Nonempty α] {n m : ℕ} {R : Gate α d} {j : ℕ} {θ : ℝ}

def remove : Module.End ℂ (Mat α) where
  toFun X := X - ntr X • 1
  map_add' X Y := by rw [ntr_add,add_smul]; abel
  map_smul' z X := by rw [ntr_smul,RingHom.id_apply,smul_sub,mul_smul]

omit [Nonempty α] in
lemma remove_apply (X : Mat α) : remove X = X - ntr X • 1 := rfl

lemma remove_trace (X : Mat α) : ntr (remove X) = 0 := by
  rw [remove_apply,ntr_sub,ntr_smul,ntr_one,mul_one,sub_self]

lemma small (X : Mat α) : ‖remove X‖ ≤ 2 * ‖X‖ := by
  rw [remove_apply]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,norm_one,mul_one]
  linarith [Endpoint.trace_bound X]

def transfer (R : Gate α d) (B : Segment d) : Module.End ℂ (Mat α) :=
  channel R.Ug B.mat

omit [Nonempty α] [NeZero d] in
lemma transfer_apply (B : Segment d) (X : Mat α) :
    transfer R B X = contract B.mat (registerSweep R X B.len) := rfl

omit [Nonempty α] [NeZero d] in
lemma transfer_one (B : Segment d) : transfer R B 1 = 1 :=
  channel_one _ R.Ug_unitary.1 B.normalized

lemma transfer_bound (B : Segment d) (X : Mat α) : ‖transfer R B X‖ ≤ ‖X‖ :=
  (contract_norm B.nonneg B.normalized _).trans (norm_spin R X _)

lemma transfer_join (B D : Segment d) (X : Mat α) :
    transfer R (B.join D) X = transfer R B (transfer R D X) :=
  contract_compose B.mat D.mat R X

omit [NeZero d] in
lemma reduce (B : Segment d) (X : Mat α) :
    remove (transfer R B X) = remove (transfer R B (remove X)) := by
  conv_rhs => rw [remove_apply X,map_sub,map_smul,transfer_one,map_sub,map_smul]
  rw [remove_apply 1,ntr_one,one_smul,sub_self,smul_zero,sub_zero]

omit [Nonempty α] in
lemma mixed_zero (X : Mat α) : transfer R (mixed 0) X = X := by
  change contract (1 : Obs d 0) (registerSweep R X 0) = X
  rw [registerSweep,← R.Uk_eq_Ug,Gate.Uk,conjTranspose_one,one_mul,mul_one,
    contract_aux,ntr_one,one_smul]

omit [Nonempty α] in
lemma mixed_one (X : Mat α) : transfer R (mixed 1) X = singleton R X := by
  change contract (1 : Obs d 1) (registerSweep R X 1) = singleton R X
  rw [registerSweep,Gate.Ug_one,Gate.Rg,← thA_conjTranspose,← thA_aux (0:Fin 1) X,
    ← map_mul,← map_mul,contract_vertex,singleton,channel,LinearMap.comp_apply,
    contract_eq,map_one,one_mul]
  rfl

lemma consecutive (hp : 0 ≤ θ) (hs : ∀ X, ntr X = 0 → hn (singleton R X) ≤ θ * hn X)
    (n : ℕ) (hz : ntr X = 0) :
    ntr (transfer R (mixed n) X) = 0 ∧ hn (transfer R (mixed n) X) ≤ θ^n * hn X := by
  induction n with
  | zero => rw [mixed_zero,hz,pow_zero,one_mul]; exact ⟨rfl,le_rfl⟩
  | succ n ih =>
    rw [Nat.add_comm n 1,← join_mixed,transfer_join,mixed_one,singleton_trace]
    refine ⟨ih.1,(hs _ ih.1).trans ?_⟩
    rw [pow_add,pow_one,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2 hp

theorem fresh_window (hq : θ < 1) (hp : 0 ≤ θ)
    (hs : ∀ X, ntr X = 0 → hn (singleton R X) ≤ θ * hn X) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ X : Mat α,
      ‖remove (transfer R (mixed k) X)‖ ≤ (1/(2*2)) * ‖remove X‖ := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hp hq).mul_const (hn (1:Mat α))
  rw [zero_mul] at ht
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop 1).and
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/(2*2))))).exists
  refine ⟨k,hk,fun X => ?_⟩
  have hh := consecutive hp hs k (remove_trace X)
  rw [reduce,remove_apply (transfer _ _ _),hh.1,zero_smul,sub_zero]
  refine (Kpz.Profile.Scatter.operator_le_hn _).trans (hh.2.trans ?_)
  have hu := left_hn (remove X) (1:Mat α)
  rw [mul_one] at hu
  refine (mul_le_mul_of_nonneg_left hu (pow_nonneg hp k)).trans ?_
  rw [mul_left_comm,mul_comm]
  exact mul_le_mul_of_nonneg_right (le_of_lt hk') (norm_nonneg _)

end Mixing
end Quadratic
end Kpz.ThermalCurrent
