import Kpz.Yangian.RootLine

/-!
# Cartan and root operators generate all left multiplications

A matrix subspace preserved on the left by the Cartan and all
raising and lowering operators is preserved by the spin basis,
by contraction against the split Casimir. It is then preserved by
every left multiplication. If the space is also a right ideal and
contains a nonzero matrix, it is the full space.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type*} [Fintype I] [Fintype J] {S : Submodule ℂ (One d)}

theorem stable_spin_left (hs : ∀ b, ∀ M ∈ S, V.T b * M ∈ S)
    {M : One d} (hm : M ∈ S) (A : One d) : A * M ∈ S := by
  have hw : A ∈ wordSpan V := by rw [wordSpan_top]; exact Submodule.mem_top
  unfold wordSpan at hw
  induction hw using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨w,rfl⟩ := hx
    induction w with
    | nil => rw [spinWord_nil,one_mul]; exact hm
    | cons a w ih => rw [spinWord_cons,mul_assoc]; exact hs a _ ih
  | zero => rw [zero_mul]; exact S.zero_mem
  | add _ _ _ _ hx hy => rw [add_mul]; exact S.add_mem hx hy
  | smul z _ _ hx => rw [smul_mul_assoc]; exact S.smul_mem z hx

theorem matrix_bimodule_top (hl : ∀ A, ∀ M ∈ S, A * M ∈ S)
    (hr : ∀ B, ∀ M ∈ S, M * B ∈ S) {X : One d} (hx : X ∈ S) (hne : X ≠ 0) :
    S = ⊤ := by
  obtain ⟨i,j,hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra! he
    exact hne (Matrix.ext he)
  apply top_unique
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  refine S.sum_mem (fun a _ => S.sum_mem (fun b _ => ?_))
  have hm := hr (Matrix.single j b (M a b)) _ (hl (Matrix.single a i (X i j)⁻¹) X hx)
  rw [Matrix.single_mul_mul_single,inv_mul_cancel₀ hij,one_mul] at hm
  exact hm

namespace RootBasis

variable (R : RootBasis V I J)

lemma spin_expansion (b : Fin N) :
    (V.cT : ℂ) • V.T b =
    (∑ a, ntr (R.H a * V.T b) • R.H a) +
      ∑ i, (ntr (R.F i * V.T b) • R.E i + ntr (R.E i * V.T b) • R.F i) := by
  rw [← coupling_project (spin_mem V b),R.dual_basis]
  simp only [add_mul, Finset.sum_mul, trR_add, trR_sum, ← mul_kronecker_mul,
    trR_kron, mul_one,RootBrackets.F]

theorem root_stable_top (hV : V.cT ≠ 0)
    (hc : ∀ a, ∀ M ∈ S, R.H a * M ∈ S)
    (he : ∀ i, ∀ M ∈ S, R.E i * M ∈ S) (hf : ∀ i, ∀ M ∈ S, R.F i * M ∈ S)
    (hr : ∀ B, ∀ M ∈ S, M * B ∈ S) {X : One d} (hx : X ∈ S) (hne : X ≠ 0) :
    S = ⊤ := by
  have hs (b : Fin N) (M : One d) (hm : M ∈ S) : V.T b * M ∈ S := by
    have hn : (V.cT : ℂ) ≠ 0 := by exact_mod_cast hV
    rw [← inv_smul_smul₀ hn (V.T b * M),← smul_mul_assoc,R.spin_expansion]
    apply S.smul_mem
    simp only [add_mul,Finset.sum_mul,smul_mul_assoc]
    exact S.add_mem (S.sum_mem fun a _ => S.smul_mem _ (hc a M hm))
      (S.sum_mem fun i _ => S.add_mem (S.smul_mem _ (he i M hm)) (S.smul_mem _ (hf i M hm)))
  exact matrix_bimodule_top (fun A _ hm => stable_spin_left hs hm A) hr hx hne

end RootBasis

end Kpz.Yangian
