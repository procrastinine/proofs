import Kpz.ThermalState.Gibbs

/-!
# Finite-volume convexity of log partition functions

We work in the eigenbasis of the interpolated Hamiltonian. The scalar
exponential is convex, so in this basis the partition function of
either endpoint dominates the sum of the exponentials of the diagonal
entries. Normalizing each of those sums to one proves log convexity.
No commutation assumption on the two Hamiltonians is needed.
-/

noncomputable section

open Matrix Finset Kpz.ThermalState
open scoped Matrix.Norms.Frobenius ComplexConjugate

namespace Kpz.ThermalHierarchy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The negative diagonal entries in a prescribed orthonormal basis. -/
def diagonalEnergy (U H : Matrix ι ι ℂ) (i : ι) := -((Uᴴ * H * U) i i).re

private theorem choose_basis {H : Matrix ι ι ℂ} (hH : Hᴴ = H) :
    ∃ (U : Matrix ι ι ℂ) (r : ι → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      H = U * diagonal (fun i => (r i:ℂ)) * Uᴴ := by
  have h : H.IsHermitian := hH
  refine ⟨h.eigenvectorUnitary, h.eigenvalues, ?_, ?_, ?_⟩
  · exact mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.2
  · exact mem_unitaryGroup_iff.mp h.eigenvectorUnitary.2
  · have := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this

private theorem partition_diag {U H : Matrix ι ι ℂ} {r : ι → ℝ}
    (hU : Uᴴ * U = 1) (hu : U * Uᴴ = 1)
    (he : H = U * diagonal (fun i => (r i:ℂ)) * Uᴴ) :
    (partition H 1).re = ∑ i, Real.exp (-r i) := by
  have hi : IsUnit U := ⟨⟨U,Uᴴ,hu,hU⟩,rfl⟩
  have hn : -H = U * diagonal (fun i => ((-r i:ℝ):ℂ)) * U⁻¹ := by
    rw [Matrix.inv_eq_left_inv hU,he]
    simp only [Complex.ofReal_neg,← diagonal_neg,mul_neg,neg_mul]
  rw [partition,weight,one_smul,hn,Matrix.exp_conj _ _ hi, Matrix.inv_eq_left_inv hU,
    trace_mul_cycle,hU,one_mul,Matrix.exp_diagonal,trace_diagonal,Pi.exp_def]
  simp only [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp,Complex.re_sum,Complex.ofReal_re]

private lemma diag_in_basis (X : Matrix ι ι ℂ) (r : ι → ℝ) (i : ι) :
    ((Xᴴ * diagonal (fun j => (r j:ℂ)) * X) i i).re =
      ∑ j, Complex.normSq (X j i) * r j := by
  rw [Matrix.mul_apply]
  simp only [mul_diagonal,conjTranspose_apply,Complex.star_def,Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_right_comm,← Complex.normSq_eq_conj_mul_self,← Complex.ofReal_mul,Complex.ofReal_re]

private lemma column_sq {X : Matrix ι ι ℂ} (hx : Xᴴ * X = 1) (i : ι) :
    ∑ j, Complex.normSq (X j i) = 1 := by
  have h := congrArg (fun Y : Matrix ι ι ℂ => (Y i i).re) hx
  simpa only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
    Complex.re_sum, Complex.ofReal_re,one_apply_eq,Complex.one_re] using h

private lemma row_sq {X : Matrix ι ι ℂ} (hx : X * Xᴴ = 1) (i : ι) :
    ∑ j, Complex.normSq (X i j) = 1 := by
  have h := congrArg (fun Y : Matrix ι ι ℂ => (Y i i).re) hx
  simpa only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Complex.mul_conj,
    Complex.re_sum, Complex.ofReal_re,one_apply_eq,Complex.one_re] using h

/-- Peierls' inequality for a finite Gibbs weight. -/
theorem peierls {U H : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (hu : U * Uᴴ = 1) (hH : Hᴴ = H) :
    ∑ i, Real.exp (diagonalEnergy U H i) ≤ (partition H 1).re := by
  obtain ⟨V,r,hV,hv,he⟩ := choose_basis hH
  let X := Vᴴ * U
  have hx : Xᴴ * X = 1 := by
    simp only [X,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V,hv,one_mul,hU]
  have hx' : X * Xᴴ = 1 := by
    simp only [X,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U,hu,one_mul,hV]
  rw [partition_diag hV hv he]
  calc
    _ ≤ ∑ i, ∑ j, Complex.normSq (X j i) * Real.exp (-r j) := by
      refine sum_le_sum fun i _ => ?_
      have hd : Uᴴ * H * U = Xᴴ * diagonal (fun j => (r j:ℂ)) * X := by
        rw [he]; simp only [X,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
      rw [diagonalEnergy,hd,diag_in_basis]
      simpa [smul_eq_mul] using convexOn_exp.map_sum_le
        (w := fun j => Complex.normSq (X j i)) (p := fun j => -r j)
        (fun _ _ => Complex.normSq_nonneg _) (column_sq hx i) (fun _ _ => Set.mem_univ _)
    _ = _ := by rw [sum_comm]; simp [← Finset.sum_mul,row_sq hx']

/-- Some orthonormal basis attains equality. -/
theorem partition_attained {H : Matrix ι ι ℂ} (hH : Hᴴ = H) :
    ∃ U : Matrix ι ι ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (partition H 1).re = ∑ i, Real.exp (diagonalEnergy U H i) := by
  obtain ⟨U,r,hU,hu,he⟩ := choose_basis hH
  refine ⟨U,hU,hu,?_⟩
  rw [partition_diag hU hu he]
  apply sum_congr rfl
  intro i _
  rw [diagonalEnergy,he,← Matrix.mul_assoc,← Matrix.mul_assoc,hU,one_mul,
    Matrix.mul_assoc,hU,mul_one,diagonal_apply_eq,Complex.ofReal_re]

omit [DecidableEq ι] in
private lemma shifted_partition (f : ι → ℝ) (c : ℝ) :
    ∑ i, Real.exp (f i - c) = (∑ i, Real.exp (f i)) / Real.exp c := by
  simp only [Real.exp_sub,Finset.sum_div]

variable [Nonempty ι]

private lemma normalized_peierls {U H : Matrix ι ι ℂ}
    (hU : Uᴴ * U = 1) (hu : U * Uᴴ = 1) (hH : Hᴴ = H) :
    ∑ i, Real.exp (diagonalEnergy U H i - Real.log (partition H 1).re) ≤ 1 := by
  have hp := partition_pos H 1 hH
  rw [shifted_partition, Real.exp_log hp, div_le_one hp]
  exact peierls hU hu hH

omit [DecidableEq ι] [Nonempty ι] in
lemma diagonalEnergy_combo (U H J : Matrix ι ι ℂ) (a b : ℝ) (i : ι) :
    diagonalEnergy U (a • H + b • J) i =
      a * diagonalEnergy U H i + b * diagonalEnergy U J i := by
  simp only [diagonalEnergy,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.add_apply,Matrix.smul_apply,Complex.add_re,Complex.real_smul,Complex.re_ofReal_mul]
  ring

/-- Convexity of the log partition function of a sum of Hermitian
Hamiltonians, including when their interaction terms overlap. -/
theorem log_partition {H J : Matrix ι ι ℂ} (hH : Hᴴ = H) (hJ : Jᴴ = J)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    Real.log (partition (a • H + b • J) 1).re ≤
      a * Real.log (partition H 1).re + b * Real.log (partition J 1).re := by
  let L := a • H + b • J
  let r := Real.log (partition H 1).re
  let s := Real.log (partition J 1).re
  have hL : Lᴴ = L := by
    simp only [L,conjTranspose_add,conjTranspose_smul,star_trivial,hH,hJ]
  obtain ⟨U,hU,hu,he⟩ := partition_attained hL
  apply Real.exp_le_exp.mp
  rw [Real.exp_log (partition_pos L 1 hL),he,
    ← div_le_one (Real.exp_pos (a*r+b*s)), ← shifted_partition]
  calc
    _ ≤ ∑ i, (a * Real.exp (diagonalEnergy U H i - r) +
        b * Real.exp (diagonalEnergy U J i - s)) := by
      apply sum_le_sum
      intro i _
      have h := convexOn_exp.2 (Set.mem_univ (diagonalEnergy U H i - r))
        (Set.mem_univ (diagonalEnergy U J i - s)) ha hb hab
      simp only [smul_eq_mul] at h
      rw [show diagonalEnergy U L i - (a*r+b*s) =
        a*(diagonalEnergy U H i - r)+b*(diagonalEnergy U J i - s) by
          rw [diagonalEnergy_combo]; ring]
      exact h
    _ ≤ 1 := by
      rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact (add_le_add
        (mul_le_mul_of_nonneg_left (normalized_peierls hU hu hH) ha)
        (mul_le_mul_of_nonneg_left (normalized_peierls hU hu hJ) hb)).trans (by simpa using hab.le)

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A constant term in the Hamiltonian can include a uniform field.
The constant subtracted from the pressure can normalize the trace or
the reference state. -/
theorem finite_pressure (H : E → Matrix ι ι ℂ)
    (hermitian : ∀ x, (H x)ᴴ = H x)
    (affine : ∀ x y (a b : ℝ), a + b = 1 → H (a • x + b • y) = a • H x + b • H y)
    (offset : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    ConvexOn ℝ Set.univ (fun x => w * (Real.log (partition (H x) 1).re - offset)) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  simp only [affine x y a b hab,smul_eq_mul]
  have h := log_partition (hermitian x) (hermitian y) ha hb hab
  convert mul_le_mul_of_nonneg_left (sub_le_sub h (le_refl offset)) hw using 1
  linear_combination -w * offset * hab

end Kpz.ThermalHierarchy
