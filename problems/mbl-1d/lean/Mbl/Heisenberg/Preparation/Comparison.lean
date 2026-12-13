module

public import Mbl.Heisenberg.Preparation.Islands
public import Mbl.Heisenberg.Preparation.PairBounds

/-!
# How the classical energy and the directional derivative label an eigenstate
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory
open scoped Matrix.Norms.L2Operator

namespace Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Mat ι}
    {e : ι → ℝ} {δ r : ℝ}

omit [Fintype ι] in
lemma realDiag_scale (a : ℝ) (e : ι → ℝ) :
    (a:ℂ) • realDiag e = realDiag (fun i => a * e i) := by
  simp only [realDiag,← Matrix.diagonal_smul,Complex.ofReal_mul]
  rfl

namespace Frame

variable (f : Frame A)

def rescale (a : ℝ) : Frame ((a:ℂ) • A) where
  U := f.U
  E := fun i => a * f.E i
  unit := f.unit
  diag := by rw [coords,mul_smul_comm,smul_mul_assoc,← coords,f.diag,realDiag_scale]

lemma slope_rescale (a : ℝ) (B : Mat ι) (i : ι) :
    (f.rescale a).slope ((a:ℂ) • B) i = (a:ℂ) * f.slope B i := by
  simp only [slope,rescale,coords,mul_smul_comm,smul_mul_assoc,Matrix.smul_apply,smul_eq_mul]

lemma slope_trace (B : Mat ι) (i : ι) :
    trace (f.projection {i} * B) = f.slope B i := by
  simpa only [pow_zero,mul_one,one_mul,sum_singleton] using f.trace_weight {i} B 0

lemma slope_near {i j : ι} {d : ι → ℝ}
    (hp : ‖f.projection {j} - select {i}‖ ≤ r) :
    ‖f.slope B j - (d i:ℂ)‖ ≤ dim ι * (r * ‖B‖) + ‖B-realDiag d‖ := by
  have he : trace (select {i} * B) = B i i := by rw [select_trace_mul,sum_singleton]
  have hc := trace_le ((f.projection {j}-select {i})*B)
  rw [sub_mul,trace_sub,f.slope_trace,he,← sub_mul] at hc
  have hh := entry_le_opNorm (B-realDiag d) i i
  rw [Matrix.sub_apply,realDiag,diagonal_apply_eq] at hh
  have ht := dist_triangle (f.slope B j) (B i i) (d i:ℂ)
  simp only [dist_eq_norm] at ht
  refine ht.trans (add_le_add (hc.trans ?_) hh)
  refine mul_le_mul_of_nonneg_left ?_ (by unfold dim; positivity)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))

end Frame

/-- At a simple diagonal reference, each perturbed eigenvalue gets a
distinct classical label. No global choice of eigenvectors is needed. -/
lemma Small.distinct (h : Small (A-realDiag e) δ r) (f : Frame A)
    (hs : ∀ i j, i ≠ j → δ ≤ |e i-e j|) {i j : ι} (hne : i ≠ j) :
    ∃ k l, k ≠ l ∧ |e k-f.E i| < δ/2 ∧ |e l-f.E j| < δ/2 ∧
      ‖f.projection {i}-select {k}‖ ≤ r ∧ ‖f.projection {j}-select {l}‖ ≤ r := by
  have hx (i : ι) : Separated e {i} δ := by
    intro k hk j hj
    rw [mem_singleton.mp hk]
    exact hs _ _ (Ne.symm (mt mem_singleton.mpr hj))
  obtain ⟨k,hk⟩ := h.covers f i
  obtain ⟨l,hl⟩ := h.covers f j
  refine ⟨k,l,?_,hk,hl,h.close_singleton f (hx k) hk,h.close_singleton f (hx l) hl⟩
  rintro rfl
  have he := (h.singleton f (hx _) hk).symm.trans (h.singleton f (hx _) hl)
  exact hne (singleton_inj.mp he)

end Spectral

end Mbl.Heisenberg
