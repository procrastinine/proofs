import Kpz.Graded.Site
import Kpz.Graded.Fresh

/-!
# Eigenvalue of the one-site channel on traceless even charges

Only the diagonal entries of the gate are needed. They involve the
occupations of two distinct even colours.
-/

noncomputable section

open Matrix Finset Kpz.Rows Kpz.CurrentBound Kpz.LaxFamily

namespace Kpz.Graded

variable {d : ℕ} {odd : Fin d → Prop} [DecidablePred odd] (s : ℕ)

def occupationSum (odd : Fin d → Prop) [DecidablePred odd] (s : ℕ) (i : Fin d) : ℝ :=
  ∑ x : Sec odd s, (cnt odd i x.1 : ℝ)

def jointSum (odd : Fin d → Prop) [DecidablePred odd] (s : ℕ) (i j : Fin d) : ℝ :=
  ∑ x : Sec odd s, (cnt odd i x.1 : ℝ) * cnt odd j x.1

lemma trace_occupation (i : Fin d) : trace ((reg odd s).e i i) = (occupationSum odd s i : ℂ) := by
  rw [reg_e_self, trace_diagonal, occupationSum]
  push_cast; rfl

lemma pairTr_joint (i j : Fin d) : pairTr odd s i j = (jointSum odd s i j : ℂ) := by
  rw [pairTr, reg_e_self, reg_e_self, diagonal_mul_diagonal, trace_diagonal, jointSum]
  push_cast; rfl

lemma ent_even_diag {i : Fin d} (hi : ¬odd i) :
    ent (gate odd s s).R i i =
      nc s s • (offset s s • 1 + Complex.I • (reg odd s).e i i) := by
  rw [ent_incoming, letter, ite_eq_left rfl, incoming, sg_even hi, mul_one, reg_par]
  simp [hi]

lemma offset_sq : star (offset s s) * offset s s = (wt s s : ℂ) - s := by
  simp only [offset, star_sub, star_mul', star_div₀, star_natCast, star_one, star_ofNat,
    show star Complex.I = -Complex.I from Complex.conj_I, Complex.star_def, Complex.conj_ofReal, wt]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

def multiplier (s : ℕ) (D t b : ℝ) :=
  (((wt s s - s) * D + (1 - s) * t + b) / (wt s s * D))

lemma siteMap_coeff {a b i j : Fin d} (ha : ¬odd a) (hb : ¬odd b) (hab : a ≠ b)
    (hi : ¬odd i) (hj : ¬odd j) (hij : i ≠ j) :
    siteMap (gate odd s s) (single i j 1) i j =
      (multiplier s (Fintype.card (Sec odd s)) (occupationSum odd s a) (jointSum odd s a b) : ℂ) := by
  have hβ : trace ((reg odd s).e i i * (reg odd s).e j j) = pairTr odd s a b := by
    rw [trace_pair s ha hb hab hi hi hj hj]
    simp [hij]
  have hI : star Complex.I * Complex.I = 1 := by
    rw [show star Complex.I = -Complex.I from Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg]
  rw [siteMap_entry, ent_even_diag s hi, ent_even_diag s hj, conjTranspose_smul, nc_star,
    smul_mul_smul_comm, nc_sq, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, reg_star,
    conjTranspose_one, add_mul, mul_add, mul_add]
  simp only [smul_mul_smul_comm, one_mul, mul_one, ntr, trace_smul, trace_add,
    smul_eq_mul, hβ, trace_one, offset_sq, hI]
  rw [trace_num s hi ha, trace_num s hj ha, trace_occupation, pairTr_joint]
  unfold multiplier
  push_cast
  rw [div_eq_mul_inv, mul_inv]
  linear_combination (occupationSum odd s a : ℂ) * (Fintype.card (Sec odd s) : ℂ)⁻¹ *
    (wt s s : ℂ)⁻¹ * linear_cancel s

end Kpz.Graded
