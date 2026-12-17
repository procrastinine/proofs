import Kpz.Yangian.Centralizer

/-!
# Automatic invariance from the all-direction test

Project the contraction with the oriented pairs onto their commutant.
Their orthogonality then forces each simultaneous spin to commute
with this commutant. It is therefore scalar by the spin-word argument.

If the local equation holds for all generators, the Jacobi identity
places each commutator of the bond with a simultaneous spin in this
scalar algebra. Such a commutator has trace zero, proving invariance.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {M : Two d}

section Project

variable [NeZero d] {P : Module.End ℂ (Two d)} (hp : TraceProjection (pairComm V) P)
include hp

lemma TraceProjection.pair_product (a b : Fin N) :
    P (oriented V (V.T a) * oriented V (V.T b)) =
    if a = b then (-adjScale V * (V.cT : ℂ)) • 1 else 0 := by
  rw [hp.ntr ((DoubleComm.pair V a).mul (DoubleComm.pair V b)), oriented_metric, V.trace_orth]
  split <;> simp

lemma TraceProjection.spin_sum (b : Fin N) :
    (∑ a, P (P (total (V.T a)) * oriented V (V.T a) * oriented V (V.T b))) =
      (-adjScale V * (V.cT : ℂ)) • P (total (V.T b)) := by
  simp only [mul_assoc, hp.pair_left (hp.mem _), hp.pair_product, mul_ite, mul_zero,
    mul_smul_comm, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma TraceProjection.spin (hV : V.cT ≠ 0) (b : Fin N) : DoubleComm V (P (total (V.T b))) := by
  have he := DoubleComm.sum univ _ (fun a =>
    (((hp.outer a).mul (DoubleComm.pair V a)).mul (DoubleComm.pair V b)))
  obtain ⟨z,hz⟩ := hp.scalar he
  simp only [sub_mul, Finset.sum_sub_distrib] at hz
  rw [← Finset.sum_mul, spin_pair_zero, zero_mul, map_sub, map_zero, zero_sub, map_sum,
    hp.spin_sum] at hz
  have hk : -adjScale V * (V.cT : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero
      (by exact_mod_cast G.Cadj_pos.ne') (by exact_mod_cast hV))) (by exact_mod_cast hV)
  intro A _
  have hae := congrArg (adM A) hz
  rw [map_neg, map_smul, map_smul, show adM A 1 = 0 by simp [ad_apply],
    smul_zero, neg_eq_zero, smul_eq_zero] at hae
  have hae' := hae.resolve_left hk
  rw [ad_apply, sub_eq_zero] at hae'
  exact hae'.symm

end Project

theorem scalar_of_comm_oriented (hV : V.cT ≠ 0)
    (hc : ∀ a, adM M (oriented V (V.T a)) = 0) : ∃ z : ℂ, M = z • 1 := by
  by_cases hd : d = 0
  · subst d
    exact ⟨0, Subsingleton.elim _ _⟩
  let : NeZero d := ⟨hd⟩
  obtain ⟨P,hp⟩ := (pairComm_star V).projection
  have hm : M ∈ pairComm V := fun a => sub_eq_zero.mp (hc a)
  have hi : Invariant V M := by
    intro a
    have he := hp.outer a M hm
    rw [sub_mul, mul_sub, hp.spin hV a M hm, sub_left_inj] at he
    exact he.symm
  exact hi.scalar_of_comm_oriented hc

lemma scalar_trace_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ}
    (hs : ∃ z : ℂ, X = z • 1) (hz : trace X = 0) : X = 0 := by
  obtain ⟨z,hz'⟩ := hs
  cases isEmpty_or_nonempty ι with
  | inl => exact Subsingleton.elim _ _
  | inr hi =>
    have he : ntr X = 0 := ntr_eq_zero_of_trace X hz
    rw [hz', ntr_smul, ntr_one, mul_one] at he
    rw [hz', he, zero_smul]

/-- Neither an invariant nor a Hermitian bond is required as input.
The coefficient may even vanish. -/
theorem invariant_of_tests {σ : ℝ} (hV : V.cT ≠ 0) (ht : ∀ a, Test V M σ (V.T a)) :
    Invariant V M := by
  have he (b : Fin N) : adM M (oriented V (V.T b)) = (σ : ℂ) • contrast (V.T b) := ht b
  intro a
  suffices hz : adM (total (V.T a)) M = 0 from (sub_eq_zero.mp hz).symm
  refine scalar_trace_zero (scalar_of_comm_oriented hV (fun b => ?_)) ?_
  · rw [ad_bracket, he, map_smul, ad_oriented, ad_contrast,
      ad_apply (V.T a), V.comm]
    simp only [map_sum, map_smul, he, Finset.smul_sum, smul_smul, mul_comm,
      mul_left_comm, sub_self]
  · rw [ad_apply, trace_sub, trace_mul_comm, sub_self]

end Kpz.Yangian
