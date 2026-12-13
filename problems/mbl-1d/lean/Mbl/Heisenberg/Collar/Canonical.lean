module

public import Mbl.Heisenberg.Collar.Gauge

/-!
# The canonical unitary on real parameters

When the Hamiltonian is Hermitian, its small spectral clusters are
orthogonal. Each labelled cluster contains a single eigenvalue. The
normalized projected columns therefore form an orthonormal eigenbasis
whose diagonal is positive and close to one.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Collar

open Matrix Finset Mbl.Memory Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Mat ι} {e : ι → ℝ} {δ r : ℝ}

omit [Fintype ι] [DecidableEq ι] in
lemma diag_real {X : Mat ι} (h : IsSelfAdjoint X) (i : ι) :
    ((X i i).re : ℂ) = X i i := by
  have hh := congrArg (fun Y : Mat ι => Y i i) h.star_eq
  rw [← Complex.conj_eq_iff_re]
  exact hh

lemma select_disjoint {s t : Finset ι} (h : Disjoint s t) :
    select s * select t = 0 := by
  rw [select,select,diagonal_mul_diagonal]
  suffices (fun i => (if i ∈ s then (1:ℂ) else 0) * (if i ∈ t then 1 else 0)) = 0 from
    by rw [this]; exact Matrix.diagonal_zero
  funext i
  by_cases hi : i ∈ s
  · simp [disjoint_left.mp h hi]
  simp [hi]

omit [DecidableEq ι] in
lemma disjoint_clusters (he : Gaps e δ) {i j : ι} (hij : i ≠ j) (E : ι → ℝ) :
    Disjoint (near e {i} δ E) (near e {j} δ E) := by
  refine disjoint_left.mpr ?_
  intro k hk hk'
  obtain ⟨a,ha,h₁⟩ := mem_near.mp hk
  obtain ⟨b,hb,h₂⟩ := mem_near.mp hk'
  obtain rfl := mem_singleton.mp ha
  obtain rfl := mem_singleton.mp hb
  have h := he a a (mem_singleton_self _) b (by simpa using Ne.symm hij)
  linarith [abs_sub_le (e a) (E k) (e b),abs_sub_comm (E k) (e b)]

lemma rows_columns_entry (e : ι → ℝ) (A : Mat ι) (i j : ι) :
    (rows e A * columns e A) i j =
      (cell e A i * cell e A j) i j / (root e A i * root e A j) := by
  simp only [Matrix.mul_apply,rows_apply,columns_apply,div_mul_div_comm,Finset.sum_div]

lemma rows_insert_entry (e : ι → ℝ) (A X : Mat ι) (i j : ι) :
    (rows e A * X * columns e A) i j =
      (cell e A i * X * cell e A j) i j / (root e A i * root e A j) := by
  have he (k : ι) : (rows e A * X) i k = (cell e A i * X) i k / root e A i := by
    simp only [Matrix.mul_apply,rows_apply,div_mul_eq_mul_div,Finset.sum_div]
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.sum_div]
  exact sum_congr rfl fun k _ => by rw [he,columns_apply,div_mul_div_comm]

variable (h : Small A δ r) (he : Gaps e δ) (hh : IsSelfAdjoint (realDiag e + A))
include h he hh

lemma cell_selfAdjoint (i : ι) : IsSelfAdjoint (cell e A i) := by
  rw [cell,h.spectral (he i) (Frame.ofHermitian hh.isHermitian)]
  exact (Frame.projection_hermitian _ _).isSelfAdjoint

lemma cell_product (i j : ι) :
    cell e A i * cell e A j = if i = j then cell e A i else 0 := by
  let f := Frame.ofHermitian hh.isHermitian
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl,cell,h.spectral (he i) f,f.projection_sq]
  rw [ite_eq_right hij,cell,cell,h.spectral (he i) f,h.spectral (he j) f]
  apply coords_injective f.unit
  rw [coords_mul f.unit,f.coord_projection,f.coord_projection,
    select_disjoint (disjoint_clusters he hij f.E),coords,mul_zero,zero_mul]

lemma root_real (i : ι) : ∃ x : ℝ, 7/8 ≤ x ∧ root e A i = (x:ℂ) := by
  have hp := cell_diag h he i
  have h₁ := (Complex.conj_eq_iff_re.mpr (diag_real (cell_selfAdjoint h he hh i) i))
  have h₂ : 0 ≤ cell e A i i i :=
    Complex.nonneg_iff.mpr ⟨by linarith,(Complex.conj_eq_iff_im.mp h₁).symm⟩
  refine ⟨_,?_,Complex.sqrt_of_nonneg h₂⟩
  exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)

lemma rows_star : rows e A = star (columns e A) := by
  ext i j
  obtain ⟨x,_,hx⟩ := root_real h he hh i
  have hc := congrArg (fun X : Mat ι => X i j) (cell_selfAdjoint h he hh i).star_eq
  change conj (cell e A i j i) = cell e A i i j at hc
  rw [rows_apply,star_eq_conjTranspose,conjTranspose_apply,columns_apply,hx,
    Complex.star_def,map_div₀,Complex.conj_ofReal,hc]

lemma unitary_columns : columns e A ∈ unitary (Mat ι) := by
  have ht : star (columns e A) * columns e A = 1 := by
    rw [← rows_star h he hh]
    ext i j
    rw [rows_columns_entry,cell_product h he hh,Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl,← root_sq]
      exact div_self (mul_ne_zero (root_ne h he i) (root_ne h he i))
    simp [hij]
  exact ⟨ht,mul_eq_one_comm.mp ht⟩

lemma diagonal_columns : ∃ E : ι → ℝ, coords (columns e A) (realDiag e + A) = realDiag E := by
  let X := coords (columns e A) (realDiag e + A)
  have hx : IsSelfAdjoint X := (coords_hermitian _ hh.isHermitian).isSelfAdjoint
  refine ⟨fun i => (X i i).re,?_⟩
  conv_rhs => rw [realDiag]
  ext i j
  by_cases hij : i = j
  · subst j
    rw [diagonal_apply_eq]
    exact (diag_real hx i).symm
  let f := Frame.ofHermitian hh.isHermitian
  have hc : Commute (cell e A i) (realDiag e + A) := by
    rw [cell,h.spectral (he i) f]
    exact f.projection_commute _
  rw [diagonal_apply_ne _ hij,coords,← rows_star h he hh,
    rows_insert_entry,hc.eq,mul_assoc,cell_product h he hh,ite_eq_right hij,
    mul_zero,Matrix.zero_apply,zero_div]

end Mbl.Heisenberg.Collar
