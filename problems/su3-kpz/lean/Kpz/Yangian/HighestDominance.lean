import Kpz.Yangian.ClassicalSelection

/-!
# Dominance of a tensor-square highest weight

The squared norm of one lowering of a highest vector is
proportional to the pairing with the corresponding root. In
particular the presence of all roots eᵢ−eⱼ with i<j forces
weakly decreasing coordinates.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian.RootBasis

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
    {R : RootBasis V I L} {X : Two d} {μ : I → ℝ}

lemma total_weight (hw : ∀ a, total (R.H a) * X = (μ a : ℂ) • X) (v : I → ℝ) :
    total (R.linearH v) * X = (↑(v ⬝ᵥ μ) : ℂ) • X := by
  simp only [linearH, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, hw,
    smul_smul, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul]

theorem dominant_pairing (hV : 0 < V.cT) (hx : X ≠ 0)
    (he : ∀ i, total (R.E i) * X = 0) (hw : ∀ a, total (R.H a) * X = (μ a : ℂ) • X)
    {i : L} (hi : R.E i ≠ 0) : 0 ≤ R.rootWeight i ⬝ᵥ μ := by
  have hh := congrArg (fun M : One d => ntr (Xᴴ * (total M * X))) (R.coroot_formula i)
  have hf : (total (R.F i))ᴴ = total (R.E i) := by
    simp only [total_apply, RootBrackets.F, conjTranspose_add, conjTranspose_kronecker,
      conjTranspose_one, conjTranspose_conjTranspose]
  have hz : Xᴴ * (total (adM (R.E i) (R.F i)) * X) =
      (total (R.F i) * X)ᴴ * (total (R.F i) * X) := by
    rw [← ad_total, ad_apply, sub_mul, mul_assoc, mul_assoc, he, mul_zero, sub_zero,
      conjTranspose_mul, hf, mul_assoc]
  simp only [map_smul, smul_mul_assoc, mul_smul_comm, hz, total_weight hw, ntr_smul] at hh
  have ht := congrArg Complex.re hh
  rw [Complex.re_ofReal_mul, Complex.mul_re, Complex.re_ofReal_mul,
    show (ntr (R.F i * R.E i)).im = 0 from norm_im _, zero_mul, sub_zero] at ht
  have hle := mul_nonneg hV.le (re_ntr_conjTranspose_mul_self_nonneg (total (R.F i) * X))
  rw [ht] at hle
  exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_right hle
    (re_ntr_conjTranspose_mul_self_pos (R.E i) hi)) (re_ntr_conjTranspose_mul_self_pos X hx)

theorem ordered_coordinates {R : RootBasis V (Fin n) L} {S : TensorSquare V J}
    {wt : J → Fin n → ℝ} {δ : ℝ} (D : S.pair.HighestSectors R R.H R.E wt)
    (hV : 0 < V.cT) (hd : 0 < δ)
    (hdiff : ∀ a b : Fin n, a < b → ∃ i, R.E i ≠ 0 ∧
      R.rootWeight i = Pi.single a δ - Pi.single b δ) (j : J) :
    Antitone (wt j) := by
  obtain ⟨X,hx,hj,he⟩ := D.source j
  intro a b hab
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  obtain ⟨i,hi,hw⟩ := hdiff a b hlt
  have hp := dominant_pairing hV hx he (D.weight j X hj he) hi
  rw [hw, sub_dotProduct, single_dotProduct, single_dotProduct,
    ← mul_sub, mul_nonneg_iff_of_pos_left hd, sub_nonneg] at hp
  exact hp

end Kpz.Yangian.RootBasis
