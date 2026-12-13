import Kpz.Profile.WaveTodaSpectral

/-!
# The common component of the height kernels

Summing over the heights selects just the first left eigenvector.
This determines the component recovered by the same linear combination
of the phases in every dimension. The argument applies to arbitrary
scalar coefficients of the modes.
-/

noncomputable section

open Matrix Finset Kpz.Profile.Cut.Jet Kpz.Profile.Scatter.Cell

namespace Kpz.Profile.Toda

variable {d : ℕ}

def green (d : ℕ) (h : ℕ → ℝ) :=
  ∑ k : Plane d, h (height k) • projection k

def kernel (d : ℕ) (h : ℕ → ℝ) := green d h * bridge d

def cross (d : ℕ) (h : ℕ → ℝ) := ((d:ℝ) / ((d:ℝ)^2-1)) • kernel d h

def gain (i : Plane d) := weight i / ((d:ℝ)^2-1)

lemma dimension_pos (hd : 2 ≤ d) : 0 < (d:ℝ) ∧ 0 < (d:ℝ)^2-1 := by
  have h : (2:ℝ) ≤ d := by exact_mod_cast hd
  constructor
  · linarith
  · nlinarith

lemma gain_pos (i : Plane d) : 0 < gain i :=
  div_pos (weight_pos i) (dimension_pos (by have := i.isLt; omega)).2

theorem gain_sum (hd : 2 ≤ d) : ∑ i : Plane d, gain i = d / 6 := by
  unfold gain
  rw [← Finset.sum_div,weight_sum]
  have h := (dimension_pos hd).2
  field_simp

theorem kernel_expansion (d : ℕ) (h : ℕ → ℝ) :
    kernel d h = ∑ k : Plane d, h (height k) • (projection k * bridge d) := by
  simp only [kernel,green,Matrix.sum_mul,Matrix.smul_mul]

theorem kernel_symmetric (d : ℕ) (h : ℕ → ℝ) : (kernel d h)ᵀ = kernel d h := by
  simp_rw [kernel_expansion,projection_symmetric,Matrix.transpose_sum,
    Matrix.transpose_smul,transpose_vecMulVec]

theorem green_weight_symmetric (d : ℕ) (h : ℕ → ℝ) :
    (green d h * diagonal weight)ᵀ = green d h * diagonal weight := by
  simp_rw [green,Matrix.sum_mul,Matrix.smul_mul,projection_weight,Matrix.transpose_sum,
    Matrix.transpose_smul,transpose_vecMulVec]

theorem kernel_initial (d : ℕ) {h : ℕ → ℝ} (hh : ∀ i : Plane d, h (height i) = 1) :
    kernel d h = bridge d := by
  simp_rw [kernel,green,hh,one_smul,projection_sum,Matrix.one_mul]

theorem cross_initial {h : ℕ → ℝ} (hh : ∀ i : Plane d, h (height i) = 1)
    (i : Plane d) : cross d h i i = gain i := by
  have hd : (d:ℝ) ≠ 0 := ((height_bound i).1.trans (height_bound i).2).ne'
  rw [cross,Matrix.smul_apply,kernel_initial d hh,bridge,Matrix.of_apply,min_self,
    smul_eq_mul,gain,weight]
  field_simp

section First

variable [NeZero (d-1)]

@[simp] theorem first_wave (i : Plane d) : wave (0 : Plane d) i = 1 := by
  simp [wave]

@[simp] theorem first_vector (i : Plane d) : vector (0 : Plane d) i = weight i := by
  rw [vector_eq,first_wave,mul_one]

@[simp] theorem first_mass (d : ℕ) [NeZero (d-1)] :
    mass (0 : Plane d) = d * ((d:ℝ)^2-1) / 6 := by
  simp [mass,dotProduct,weight_sum]

theorem vector_sum {k : Plane d} (hk : k ≠ 0) : ∑ i, vector k i = 0 := by
  simpa only [dotProduct,first_wave,one_mul] using orthogonal hk.symm

theorem first_left (d : ℕ) [NeZero (d-1)] :
    (fun _ : Plane d => (1:ℝ)) ᵥ* generator d = fun _ => 2 := by
  have he := wave_eigen (0 : Plane d)
  rw [show wave (0:Plane d) = (fun _ => 1) from funext first_wave] at he
  funext i
  simpa [Pi.smul_apply] using congrFun he i

theorem projection_row (k i : Plane d) :
    ∑ j, (projection k * bridge d) i j = if k = 0 then weight i / 2 else 0 := by
  simp only [projection_symmetric,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
    ← Finset.mul_sum]
  split
  · subst k
    have hm : ∑ j, vector (0 : Plane d) j = mass (0 : Plane d) := by
      simp only [mass,dotProduct,first_wave,one_mul]
    rw [hm,first_vector,Fin.val_zero,eigen_zero]
    have hp := mass_pos (0 : Plane d)
    field_simp
  · rw [vector_sum (by assumption),mul_zero,mul_zero]

end First

theorem kernel_row (h : ℕ → ℝ) (i : Plane d) :
    (∑ j, kernel d h i j) = weight i / 2 * h 1 := by
  let : NeZero (d-1) := ⟨by have := i.isLt; omega⟩
  rw [kernel_expansion]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,projection_row]
  simp [height,mul_comm]

theorem kernel_col (h : ℕ → ℝ) (j : Plane d) :
    (∑ i, kernel d h i j) = weight j / 2 * h 1 := by
  change (∑ i, (kernel d h)ᵀ j i) = _
  rw [kernel_symmetric,kernel_row]

theorem kernel_sum (d : ℕ) (h : ℕ → ℝ) :
    (∑ i, ∑ j, kernel d h i j) = d * ((d:ℝ)^2-1) / 12 * h 1 := by
  simp_rw [kernel_row,← Finset.sum_mul,← Finset.sum_div,weight_sum]
  ring

theorem cross_mean (hd : 2 ≤ d) :
    (6 / (d:ℝ)) * ∑ i : Plane d, gain i = 1 := by
  rw [gain_sum hd]
  have hp := (dimension_pos hd).1
  field_simp

theorem cross_row (h : ℕ → ℝ) (i : Plane d) :
    (6 / (d:ℝ)) * ∑ j, cross d h i j = 3 * gain i * h 1 := by
  have hd : 2 ≤ d := by have := i.isLt; omega
  obtain ⟨hp,hp'⟩ := dimension_pos hd
  simp only [cross,Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum,kernel_row,gain]
  field_simp
  ring

theorem cross_sum (hd : 2 ≤ d) (h : ℕ → ℝ) :
    (6 / (d:ℝ))^2 * ∑ i, ∑ j, cross d h i j = 3 * h 1 := by
  obtain ⟨hp,hp'⟩ := dimension_pos hd
  simp only [cross,Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum,kernel_sum]
  field_simp
  ring

theorem cross_orthogonal (hd : 2 ≤ d) (h : ℕ → ℝ) (i : Plane d) :
    (6/(d:ℝ)) * ∑ j, cross d h i j -
      gain i * ((6/(d:ℝ))^2 * ∑ a, ∑ b, cross d h a b) = 0 := by
  rw [cross_row,cross_sum hd]
  ring

end Kpz.Profile.Toda
