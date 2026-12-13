module

public import Mbl.Heisenberg.Collar.Canonical

/-!
# Uniqueness of the normalized eigenbasis

A unitary diagonalizing a small perturbation has the canonical ordering
and phases if its diagonal entries are positive reals at least one half.
This criterion compares different choices of unperturbed energies and
also identifies the eigenbasis when a cut splits into two independent
subintervals.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Collar

open Matrix Finset Mbl.Memory Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A V : Mat ι} {e : ι → ℝ} {δ r : ℝ}

lemma projection_entry {H : Mat ι} (f : Frame H) (i j k : ι) :
    f.projection {k} i j = f.U i k * star (f.U j k) := by
  rw [Frame.projection,coords,star_star,Matrix.mul_apply,
    Finset.sum_eq_single k]
  · rw [select,mul_diagonal,ite_eq_left (mem_singleton_self _),mul_one,
      star_eq_conjTranspose,conjTranspose_apply]
  · intro l _ hl
    simp [select,mul_diagonal,hl]
  · simp

private lemma near_label (h : Small A δ r) (he : Gaps e δ)
    (f : Frame (realDiag e + A)) (i : ι) (hv : 1/2 ≤ ‖f.U i i‖) :
    near e {i} δ f.E = {i} := by
  have hs := (Frame.standard e).cross f i i
  simp only [Frame.standard,star_one,one_mul,sub_add_cancel_left,norm_neg] at hs
  have hx := (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans hs
  have hn : 4 * ‖A‖ ≤ δ * (1/2) := by
    refine le_trans ?_ (h.norm.trans (mul_le_mul_of_nonneg_left h.half h.gap.le))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg A) (dim_one i))
      (by norm_num)
  refine (eq_of_subset_of_card_le (singleton_subset_iff.mpr
    (mem_near.mpr ⟨i,mem_singleton_self _,?_⟩)) (h.near_card (he i) f).le).symm
  linarith [h.gap]

lemma unique_columns (h : Small A δ r) (he : Gaps e δ)
    (hV : V ∈ unitary (Mat ι))
    (hd : ∃ E : ι → ℝ, coords V (realDiag e + A) = realDiag E)
    (hv : ∀ i, ∃ x : ℝ, 1/2 ≤ x ∧ V i i = (x:ℂ)) :
    columns e A = V := by
  obtain ⟨E,hE⟩ := hd
  let f : Frame (realDiag e + A) := ⟨V,E,hV,hE⟩
  ext i j
  obtain ⟨x,hx,hv'⟩ := hv j
  have hp : 0 < x := by linarith
  have h₁ : 1/2 ≤ ‖f.U j j‖ := by
    change 1/2 ≤ ‖V j j‖
    rw [hv',Complex.norm_real,Real.norm_of_nonneg hp.le]
    exact hx
  have h₂ (a : ι) : cell e A j a j = V a j * (x:ℂ) := by
    rw [cell,h.spectral (he j) f,near_label h he f j h₁,projection_entry]
    change V a j * star (V j j) = _
    rw [hv',Complex.star_def,Complex.conj_ofReal]
  have hs : 0 ≤ ((x^2:ℝ):ℂ) := Complex.nonneg_iff.mpr
    ⟨by rw [Complex.ofReal_re]; exact sq_nonneg _,(Complex.ofReal_im _).symm⟩
  have hh : root e A j = (x:ℂ) := by
    rw [root,h₂,hv',← sq,← Complex.ofReal_pow,Complex.sqrt_of_nonneg hs,
      Complex.ofReal_re,Real.sqrt_sq hp.le]
  rw [columns_apply,h₂,hh,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]

lemma canonical_diagonal (h : Small A δ r) (he : Gaps e δ)
    (hh : IsSelfAdjoint (realDiag e + A)) (i : ι) :
    ∃ x : ℝ, 7/8 ≤ x ∧ columns e A i i = (x:ℂ) := by
  rw [columns_diag h he]
  exact root_real h he hh i

lemma columns_agree {B : Mat ι} {d : ι → ℝ}
    (h : Small A δ r) (he : Gaps e δ) (h' : Small B δ r) (hd : Gaps d δ)
    (hh : IsSelfAdjoint (realDiag d + B)) (eq : realDiag e + A = realDiag d + B) :
    columns e A = columns d B := by
  refine unique_columns h he (unitary_columns h' hd hh) ?_ (fun i => ?_)
  · rw [eq]
    exact diagonal_columns h' hd hh
  · obtain ⟨x,hx,hv⟩ := canonical_diagonal h' hd hh i
    exact ⟨x,by linarith,hv⟩

lemma cell_diagonal (h : Small A δ r) (he : Gaps e δ)
    (ha : ∀ i, Commute (select {i}) A) (i : ι) : cell e A i = select {i} := by
  have ht : step e {i} A 0 = 0 := by
    ext a b
    simp [step,(ha i).eq]
  rw [cell,projector,h.lim_eq (he i) ht (norm_zero.trans_le h.radius),add_zero]

lemma columns_identity (h : Small A δ r) (he : Gaps e δ)
    (ha : ∀ i, Commute (select {i}) A) : columns e A = 1 ∧ rows e A = 1 := by
  have hc := cell_diagonal h he ha
  constructor <;> ext i j <;> by_cases hij : i = j <;>
    simp [root,hc,select,Matrix.one_apply,hij]

end Mbl.Heisenberg.Collar
