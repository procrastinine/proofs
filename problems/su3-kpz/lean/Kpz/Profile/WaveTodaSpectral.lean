import Kpz.Profile.WaveTodaCartan

/-!
# Orthogonal modes of the height matrix

A right eigenvector is a polynomial sampled at the heights and
multiplied by the height weights. Removing these weights gives a
left eigenvector. The corresponding rank-one matrices are the
spectral projections and sum to the identity.
-/

noncomputable section

open Matrix Finset Kpz.Profile.Cut.Jet Kpz.Profile.Scatter.Cell

namespace Kpz.Profile.Toda

variable {d : ℕ}

def wave (k i : Plane d) := (mode d k.val).eval ((height i:ℝ)-1)

def mass (k : Plane d) := wave k ⬝ᵥ vector k

def dual (k : Plane d) := (mass k)⁻¹ • wave k

def projection (k : Plane d) : Matrix (Plane d) (Plane d) ℝ :=
  vecMulVec (vector k) (dual k)

lemma vector_eq (k i : Plane d) : vector k i = weight i * wave k i := rfl

lemma cartan_eigen (k : Plane d) : cartan d *ᵥ vector k = eigen k.val • wave k :=
  funext (cartan_vector k)

lemma wave_diagonal (k : Plane d) : wave k ᵥ* diagonal weight = vector k := by
  funext i
  rw [vecMul_diagonal,vector_eq,mul_comm]

theorem wave_eigen (k : Plane d) : wave k ᵥ* generator d = eigen k.val • wave k := by
  rw [generator,← vecMul_vecMul,wave_diagonal,← mulVec_transpose,cartan_transpose,cartan_eigen]

theorem orthogonal {k l : Plane d} (h : k ≠ l) : wave k ⬝ᵥ vector l = 0 := by
  have he := dotProduct_mulVec (wave k) (generator d) (vector l)
  rw [wave_eigen,vector_eigen,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul] at he
  have hne : eigen l.val ≠ eigen k.val := fun e => h (Fin.ext (eigen_strict.injective e.symm))
  exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr he))).resolve_left
    (sub_ne_zero.mpr hne)

lemma mass_eq (k : Plane d) : mass k = ∑ i, weight i * (wave k i)^2 := by
  rw [mass,dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vector_eq]
  ring

theorem mass_pos (k : Plane d) : 0 < mass k := by
  rw [mass_eq]
  refine Finset.sum_pos' (fun i _ => mul_nonneg (weight_pos _).le (sq_nonneg _)) ?_
  have hn : ∃ i, wave k i ≠ 0 := by
    by_contra! h
    apply vector_nonzero k
    funext i
    rw [vector_eq,h,mul_zero,Pi.zero_apply]
  obtain ⟨i,hi⟩ := hn
  exact ⟨i,mem_univ _,mul_pos (weight_pos _) (sq_pos_of_ne_zero hi)⟩

theorem dual_pair (k l : Plane d) : dual k ⬝ᵥ vector l = if k = l then 1 else 0 := by
  rw [dual,smul_dotProduct,smul_eq_mul]
  split
  · subst l
    exact inv_mul_cancel₀ (mass_pos k).ne'
  · rw [orthogonal (by assumption),mul_zero]

theorem projection_mul (k l : Plane d) :
    projection k * projection l = if k = l then projection k else 0 := by
  rw [projection,projection,vecMulVec_mul_vecMulVec,dual_pair,vecMulVec_smul]
  split
  · subst l
    rw [one_smul]
  · rw [zero_smul]

theorem projection_sum (d : ℕ) : ∑ k : Plane d, projection k = 1 := by
  let V : Matrix (Plane d) (Plane d) ℝ := Matrix.of fun i k => vector k i
  let L : Matrix (Plane d) (Plane d) ℝ := Matrix.of dual
  have hl : L * V = 1 := by
    ext k l
    rw [Matrix.one_apply]
    exact dual_pair k l
  have hr : V * L = 1 := mul_eq_one_comm.mp hl
  refine Eq.trans ?_ hr
  ext i j
  rw [Matrix.sum_apply,Matrix.mul_apply]
  rfl

theorem generator_projection (k : Plane d) :
    generator d * projection k = eigen k.val • projection k := by
  rw [projection,mul_vecMulVec,vector_eigen,smul_vecMulVec]

theorem projection_generator (k : Plane d) :
    projection k * generator d = eigen k.val • projection k := by
  rw [projection,vecMulVec_mul,dual,smul_vecMul,wave_eigen,smul_comm,
    vecMulVec_smul]

theorem generator_spectral (d : ℕ) :
    generator d = ∑ k : Plane d, eigen k.val • projection k := by
  simp_rw [← generator_projection,← Matrix.mul_sum,projection_sum,Matrix.mul_one]

theorem projection_bridge (k : Plane d) :
    projection k * diagonal weight = eigen k.val • (projection k * bridge d) := by
  rw [← Matrix.smul_mul,← projection_generator,Matrix.mul_assoc,generator,Matrix.mul_assoc,
    cartan_bridge,Matrix.mul_one]

theorem projection_weight (k : Plane d) :
    projection k * diagonal weight = (mass k)⁻¹ • vecMulVec (vector k) (vector k) := by
  rw [projection,vecMulVec_mul,dual,smul_vecMul,wave_diagonal,vecMulVec_smul]

theorem projection_symmetric (k : Plane d) :
    projection k * bridge d =
      (eigen k.val * mass k)⁻¹ • vecMulVec (vector k) (vector k) := by
  rw [mul_inv,← smul_smul,← projection_weight,projection_bridge,
    inv_smul_smul₀ (eigen_pos _).ne']

end Kpz.Profile.Toda
