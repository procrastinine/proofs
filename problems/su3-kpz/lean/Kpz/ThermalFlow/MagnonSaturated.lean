import Kpz.ThermalFlow.MagnonVacuum

/-!
# A highest-weight row in two copies of the site

Multiplication on the right by a lowering operator raises the
weight of a row. Induction on lowering words in the two factors
then detects the row using only its value on the vacuum.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian.Magnon

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K}
    {x : Matrix (Fin d) Unit ℂ} {ν u ρ : I → ℝ} {f : K → ℕ} {h : Two d}

open RootBasis

/-- A row at or above the maximal weight, vanishing there on the
product of the polarized vectors. -/
private def Above (x : Matrix (Fin d) Unit ℂ) (H : Two d) (e₀ : ℝ) (W : Two d) :=
  ∃ a : ℝ, 0 ≤ a ∧ W * H = ((e₀ + a : ℝ) : ℂ) • W ∧
    (a = 0 → W * (vacuum x ⊗ₖ vacuum x) = 0)

private lemma above_lower {H W F : Two d} {e₀ b : ℝ} (hW : Above x H e₀ W)
    (hf : adM H F = -(b : ℂ) • F) (hb : 0 < b) : Above x H e₀ (W*F) := by
  obtain ⟨a,ha,hw,_⟩ := hW
  refine ⟨a+b,by positivity,?_,fun h => (ne_of_gt (by positivity : 0 < a+b) h).elim⟩
  rw [ad_apply,neg_smul] at hf
  have h : F * H = H * F + (b:ℂ) • F := by rw [add_comm,← sub_eq_iff_eq_add,← neg_sub,hf,neg_neg]
  rw [Matrix.mul_assoc,h,
    Matrix.mul_add,← Matrix.mul_assoc,hw,Matrix.smul_mul,Matrix.mul_smul,
    ← add_smul,← Complex.ofReal_add,add_assoc]

private lemma above_vacuum {W : Two d} (hx : R.HighestColumn ν x)
    (hW : Above x (total (R.linearH u)) (2*(u ⬝ᵥ ν)) W) :
    W * (vacuum x ⊗ₖ vacuum x) = 0 := by
  obtain ⟨a,_,hw,hz⟩ := hW
  by_cases ha : a = 0
  · exact hz ha
  have hL : total (R.linearH u) * (vacuum x ⊗ₖ vacuum x) =
      (((2 * (u ⬝ᵥ ν)):ℝ):ℂ) • (vacuum x ⊗ₖ vacuum x) := by
    rw [total_apply,Matrix.add_mul,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,
      (vacuum_weight hx).linear,smul_kronecker,kronecker_smul,
      ← add_smul,two_mul,Complex.ofReal_add,dotProduct]
  have he := congrArg (fun M => M * (vacuum x ⊗ₖ vacuum x)) hw
  rw [Matrix.mul_assoc,hL,Matrix.mul_smul,Matrix.smul_mul,Complex.ofReal_add,add_smul] at he
  exact (smul_eq_zero.mp (left_eq_add.mp he)).resolve_left (by exact_mod_cast ha)

private lemma above_matrix (hx : R.HighestColumn ν x) (hu : ∀ j, 0 < R.values u j)
    {A B : One d} (hA : R.Lowered x A) (hB : R.Lowered x B) {W : Two d}
    (hW : Above x (total (R.linearH u)) (2*(u ⬝ᵥ ν)) W) : W * (A ⊗ₖ B) = 0 := by
  induction hA generalizing W with
  | start c =>
    induction hB generalizing W with
    | start b =>
      have he := congrArg (fun M => M * ((x*c) ⊗ₖ (x*b))) (above_vacuum hx hW)
      rwa [Matrix.mul_assoc,← mul_kronecker_mul,← Matrix.mul_assoc,
        ← Matrix.mul_assoc,fixes hx.nonzero,Matrix.zero_mul] at he
    | zero => rw [kronecker_zero,Matrix.mul_zero]
    | add _ _ ih ik => rw [kronecker_add,Matrix.mul_add,ih hW,ik hW,add_zero]
    | smul z _ ih => rw [kronecker_smul,Matrix.mul_smul,ih hW,smul_zero]
    | @lower j B _ ih =>
      have he : adM (total (R.linearH u)) (1 ⊗ₖ R.F j) = -(R.values u j:ℂ) • (1 ⊗ₖ R.F j) := by
        rw [total_apply,ad_right,R.linearH_lower,kronecker_smul]
      have h := ih (above_lower hW he (hu j))
      rwa [Matrix.mul_assoc,← mul_kronecker_mul,Matrix.one_mul] at h
  | zero => rw [zero_kronecker,Matrix.mul_zero]
  | add _ _ ih ik => rw [add_kronecker,Matrix.mul_add,ih hW,ik hW,add_zero]
  | smul z _ ih => rw [smul_kronecker,Matrix.mul_smul,ih hW,smul_zero]
  | @lower j A _ ih =>
    have he : adM (total (R.linearH u)) (R.F j ⊗ₖ 1) = -(R.values u j:ℂ) • (R.F j ⊗ₖ 1) := by
      rw [total_apply,ad_left,R.linearH_lower,smul_kronecker]
    have h := ih (above_lower hW he (hu j))
    rwa [Matrix.mul_assoc,← mul_kronecker_mul,Matrix.one_mul] at h

theorem top_energy (hx : R.HighestColumn ν x) (hu : ∀ j, 0 < R.values u j)
    (hV : V.cT ≠ 0) (hi : Invariant V h) (hh : hᴴ = h) :
    ∃ e : ℂ, h * (vacuum x ⊗ₖ vacuum x) = e • (vacuum x ⊗ₖ vacuum x) := by
  obtain ⟨z,hz⟩ := sandwich x h
  have hc : OnSite h (R.linearH u) := hi.onSite_image
    (Submodule.sum_mem _ fun a _ => (lieImage V).smul_mem _ (R.cartan a))
  let P := vacuum x ⊗ₖ vacuum x
  have hW : Above x (total (R.linearH u)) (2*(u ⬝ᵥ ν)) (P*h - z • P) := by
    refine ⟨0,le_rfl,?_,fun _ => ?_⟩
    · unfold P
      rw [Matrix.sub_mul,Matrix.mul_assoc,hc,← Matrix.mul_assoc,Matrix.smul_mul,
        vacuum_pair hx,Matrix.smul_mul,smul_comm z,smul_sub,add_zero]
    · unfold P
      rw [Matrix.sub_mul,hz,Matrix.smul_mul,← mul_kronecker_mul,vacuum_idem hx.nonzero,sub_self]
  have he := above_matrix hx hu (Lowered.all hx hV 1) (Lowered.all hx hV 1) hW
  rw [one_kronecker_one,Matrix.mul_one,sub_eq_zero] at he
  refine ⟨star z,?_⟩
  simpa only [P,conjTranspose_mul,hh,conjTranspose_smul,conjTranspose_kronecker,vacuum_herm]
    using congrArg conjTranspose he

end Kpz.Yangian.Magnon
