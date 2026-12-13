import Kpz.Profile.ScatterHighestLine
import Kpz.Profile.ScatterEndpoint

/-!
# The infinitesimal action and its commutant

Contracting the transposed generator with a physical matrix gives a
complex-linear map preserving brackets and adjoints. An auxiliary
operator commuting with its image preserves the highest line. Its
restriction there then determines its action on the entire cyclic
module.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d a s : ℕ}
  (R : RectangleModule ι d a s)

def action : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun M := contract M R.X
  map_add' M N := by
    simp only [contract, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [contract, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
      smul_smul]

lemma action_single (i j : Fin d) (c : ℂ) :
    R.action (Matrix.single i j c) = c • R.X j i := by
  change contract (Matrix.single i j c) R.X = _
  simp [contract, Matrix.single_apply, ite_and]

lemma action_adjoint (M : Matrix (Fin d) (Fin d) ℂ) :
    R.action Mᴴ = (R.action M)ᴴ := by
  induction M using Matrix.induction_on' with
  | h_zero => simp
  | h_add M N hm hn => rw [conjTranspose_add, map_add, hm, hn, map_add, conjTranspose_add]
  | h_std_basis i j c =>
    rw [conjTranspose_single, R.action_single, R.action_single, conjTranspose_smul,
      R.toPrimitive.star_entry]

private lemma single_product (i j k l : Fin d) (b c : ℂ) :
    Matrix.single i j b * Matrix.single k l c =
      if j = k then Matrix.single i l (b * c) else 0 := by
  by_cases h : j = k
  · subst j
    rw [ite_eq_left rfl, Matrix.single_mul_single_same]
  rw [ite_eq_right h, Matrix.single_mul_single_of_ne _ _ _ _ h]

lemma action_bracket (M N : Matrix (Fin d) (Fin d) ℂ) :
    R.action (M * N - N * M) = R.action M * R.action N - R.action N * R.action M := by
  induction M using Matrix.induction_on' with
  | h_zero => simp
  | h_add P Q hp hq =>
    rw [Matrix.add_mul, Matrix.mul_add, add_sub_add_comm, map_add, hp, hq, map_add,
      Matrix.add_mul, Matrix.mul_add, add_sub_add_comm]
  | h_std_basis i j b =>
    induction N using Matrix.induction_on' with
    | h_zero => simp
    | h_add P Q hp hq =>
      rw [Matrix.mul_add, Matrix.add_mul, add_sub_add_comm, map_add, hp, hq, map_add,
        Matrix.mul_add, Matrix.add_mul, add_sub_add_comm]
    | h_std_basis k l c =>
      rw [single_product, single_product, map_sub, R.action_single, R.action_single,
        smul_mul_smul_comm, smul_mul_smul_comm, mul_comm c b, ← smul_sub, R.bracket]
      split_ifs <;> simp [R.action_single, smul_sub]

lemma commutant (M : Matrix ι ι ℂ) (hm : ∀ i j, Commute M (R.X i j)) :
    ∃ c : ℂ, M = c • 1 := by
  have h : Extremal R.X (M *ᵥ R.ξ) (fun i => (level a s i : ℂ)) := by
    constructor
    · intro i
      rw [mulVec_mulVec, (hm i i).symm.eq, ← mulVec_mulVec, R.toPrimitive.highest.diag,
        mulVec_smul]
    intro i j hij
    rw [mulVec_mulVec, (hm i j).symm.eq, ← mulVec_mulVec, R.toPrimitive.highest.kill i j hij,
      mulVec_zero]
  let c := star R.ξ ⬝ᵥ M *ᵥ R.ξ
  let K := LinearMap.ker (M - c • 1).mulVecLin
  have hK (v : ι → ℂ) : v ∈ K ↔ M *ᵥ v = c • v := by
    change (M - c • 1) *ᵥ v = 0 ↔ _
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  have h₀ : R.ξ ∈ K := (hK _).mpr (R.highest_line h)
  have hs : Stable K R.X := by
    intro i j v hv
    rw [hK, mulVec_mulVec, (hm i j).eq, ← mulVec_mulVec, (hK _).mp hv, mulVec_smul]
  refine ⟨c, Matrix.ext_of_mulVec_single fun i => ?_⟩
  rw [smul_mulVec, one_mulVec]
  exact (hK _).mp (R.cyclic _ h₀ hs _)

end Kpz.Profile.Scatter.RectangleModule
