import Kpz.Yangian.TorusSpectrum

/-!
# Normalized root vectors and one-dimensional root spaces

The mixed bracket of two operators of the same weight commutes with
the whole torus. Pairing with each torus direction determines that
bracket. A squared commutator identity then rules out two orthogonal
operators at any nonzero weight.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.RootConstruction

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

namespace Torus

variable {C : Torus V r} {w v : Fin r → ℝ} {X Y : One d}

def direction (C : Torus V r) (w : Fin r → ℝ) : One d := ∑ i, (w i : ℂ) • C.H i

lemma direction_zero (C : Torus V r) (w : Fin r → ℝ) : C.Eigen 0 (C.direction w) := by
  refine eigen_zero_iff.mpr ⟨(lieImage V).sum_mem
    (fun i _ => (lieImage V).smul_mem _ (C.cartan i)),?_⟩
  intro i
  simp [direction,map_sum,C.abelian]

lemma direction_trace (C : Torus V r) (w : Fin r → ℝ) (i : Fin r) :
    ntr (C.H i * C.direction w) = (w i : ℂ) * V.cT := by
  simp only [direction, Finset.mul_sum, ntr_sum, mul_smul_comm, ntr_smul, C.orth, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma Eigen.value (h : C.Eigen v X) (w : Fin r → ℝ) :
    adM (C.direction w) X = ((w ⬝ᵥ v : ℝ) : ℂ) • X := by
  simp only [direction,ad_sum_left,ad_smul_left,h.eq,smul_smul,dotProduct,
    Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_smul]

lemma Eigen.mixed (h : C.Eigen w X) (k : C.Eigen w Y) (hV : V.cT ≠ 0) :
    adM Y Xᴴ = (ntr (Xᴴ * Y) / V.cT) • C.direction w := by
  have he := k.bracket h.adj
  rw [add_neg_cancel] at he
  have hs := he.sub ((C.direction_zero w).scale (ntr (Xᴴ * Y) / V.cT))
  apply sub_eq_zero.mp
  apply C.zero hV hs.mem (eigen_zero_iff.mp hs).2
  intro a
  rw [mul_sub,ntr_sub, ← ntr_ad_swap,k.eq,smul_mul_assoc,ntr_smul,ntr_mul_comm Y,
    mul_smul_comm,ntr_smul,C.direction_trace]
  have hc := Complex.ofReal_ne_zero.mpr hV
  field_simp
  ring

structure UnitRoot (C : Torus V r) (w : Fin r → ℝ) (X : One d) : Prop extends C.Eigen w X where
  unit : ntr (Xᴴ * X) = (V.cT : ℂ)

lemma Eigen.normalize (h : C.Eigen w X) (hV : 0 < V.cT) (hn : X ≠ 0) :
    ∃ t : ℝ, C.UnitRoot w ((t:ℂ) • X) := by
  let q := ntr (Xᴴ * X)
  have hp : 0 < q.re := re_ntr_conjTranspose_mul_self_pos _ hn
  have hq : (q.re : ℂ) = q := by
    have hq : star q = q := by
      rw [show q = ntr (Xᴴ * X) from rfl, ← ntr_conjTranspose,conjTranspose_mul,
        conjTranspose_conjTranspose]
    rw [Complex.re_eq_add_conj,← Complex.star_def,hq]
    ring
  let t := Real.sqrt (V.cT / q.re)
  have ht : t * t = V.cT / q.re := Real.mul_self_sqrt (div_nonneg hV.le hp.le)
  refine ⟨t,h.scale _,?_⟩
  rw [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,
    mul_smul_comm,ntr_smul,ntr_smul,← mul_assoc,← Complex.ofReal_mul,ht]
  change ((V.cT / q.re : ℝ) : ℂ) * q = _
  rw [← hq,Complex.ofReal_re, ← Complex.ofReal_mul, div_mul_cancel₀ _ hp.ne']

lemma UnitRoot.ne_zero (h : C.UnitRoot w X) (hV : V.cT ≠ 0) : X ≠ 0 := by
  intro e
  have hu := h.unit
  rw [e,mul_zero,ntr_eq_zero_of_trace _ (trace_zero _ _)] at hu
  exact hV (Complex.ofReal_eq_zero.mp hu.symm)

lemma UnitRoot.coroot (h : C.UnitRoot w X) (hV : V.cT ≠ 0) :
    adM X Xᴴ = C.direction w := by
  rw [h.toEigen.mixed h.toEigen hV,h.unit,div_self (Complex.ofReal_ne_zero.mpr hV),one_smul]

lemma inner_ad (T X Y : One d) :
    ntr ((adM T X)ᴴ * Y) = ntr (Xᴴ * adM Tᴴ Y) := by
  have he : (adM T X)ᴴ = adM Xᴴ Tᴴ := by
    rw [ad_apply,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,ad_apply]
  rw [he,ntr_ad_swap]

lemma UnitRoot.norm_diff (h : C.UnitRoot w X) (hV : V.cT ≠ 0) (k : C.Eigen v Y) :
    (ntr ((adM Xᴴ Y)ᴴ * adM Xᴴ Y)).re =
    (ntr ((adM X Y)ᴴ * adM X Y)).re + (w ⬝ᵥ v) * (ntr (Yᴴ * Y)).re := by
  have he := ad_bracket X Xᴴ Y
  rw [h.coroot hV,k.value] at he
  rw [inner_ad,inner_ad,conjTranspose_conjTranspose,← sub_eq_iff_eq_add',
    ← Complex.sub_re,← ntr_sub,← mul_sub,← he,mul_smul_comm,ntr_smul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

lemma UnitRoot.spans (h : C.UnitRoot w X) (hV : V.cT ≠ 0) (hw : w ≠ 0)
    (k : C.Eigen w Y) : Y = (ntr (Xᴴ * Y) / V.cT) • X := by
  let Z := Y - (ntr (Xᴴ * Y) / V.cT) • X
  have hz : C.Eigen w Z := k.sub (h.toEigen.scale _)
  have ho : ntr (Xᴴ * Z) = 0 := by
    unfold Z
    rw [mul_sub,ntr_sub,mul_smul_comm,ntr_smul,h.unit,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hV),sub_self]
  have he := h.norm_diff hV hz
  have hf : adM Xᴴ Z = 0 := by
    rw [ad_skew,h.toEigen.mixed hz hV,ho,zero_div,zero_smul,neg_zero]
  rw [hf,mul_zero,ntr_eq_zero_of_trace _ (trace_zero _ _),Complex.zero_re] at he
  apply sub_eq_zero.mp
  change Z = 0
  by_contra hn
  have hp : 0 < w ⬝ᵥ w :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (w i))
      (Ne.symm (mt dotProduct_self_eq_zero.mp hw))
  exact (ne_of_lt (add_pos_of_nonneg_of_pos (re_ntr_conjTranspose_mul_self_nonneg _)
    (mul_pos hp (re_ntr_conjTranspose_mul_self_pos _ hn)))) he

end Torus
end Kpz.Yangian.RootConstruction

