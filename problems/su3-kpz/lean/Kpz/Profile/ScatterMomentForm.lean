import Kpz.Profile.ScatterMomentSeries
import Kpz.Profile.ScatterOpticalDual

/-!
# Derivative pairings on a momentum fibre

If an operator commutes with the evolution, the derivative of its
expectation is skew under taking adjoints. We use this form so that
products of transfer rows are tested by their ordinary Gram matrices.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory Kpz.Lax Kpz.CurrentBound Kpz.Rows
  Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Optical
open Kpz.LaxFamily Scatter Scatter.RectangleModule Cut

variable {n d a s : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {q : Matrix (Fin d) (Fin d) ℂ} {k : ℝ}

def derivativePair (q : Matrix (Fin d) (Fin d) ℂ) (k : ℝ) (T : Kf d →L[ℂ] Kf d) :=
  ⟪ck k • xk q k,T (ek q k)⟫_ℂ

def timeInvariant (k : ℝ) (T : Kf d →L[ℂ] Kf d) :=
  ∀ t : ℝ, T * (swapBond d).Uf t k = (swapBond d).Uf t k * T

variable {A B : Kf d →L[ℂ] Kf d}

lemma timeInvariant.apply (hA : timeInvariant k A) (t : ℝ) (x : Kf d) :
    A ((swapBond d).Uf t k x) = (swapBond d).Uf t k (A x) :=
  congrArg (fun T => T x) (hA t)

lemma timeInvariant.adj (hA : timeInvariant k A) : timeInvariant k (ContinuousLinearMap.adjoint A) := by
  intro t
  have h := congrArg ContinuousLinearMap.adjoint (hA (-t))
  change ContinuousLinearMap.adjoint (A.comp ((swapBond d).Uf (-t) k)) =
    ContinuousLinearMap.adjoint (((swapBond d).Uf (-t) k).comp A) at h
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
    Bond.Uf_adjoint,neg_neg] at h
  exact h.symm

lemma timeInvariant.mul (hA : timeInvariant k A) (hB : timeInvariant k B) :
    timeInvariant k (A * B) := by
  intro t
  rw [mul_assoc,hB,←mul_assoc,hA,mul_assoc]

lemma timeInvariant.sub (hA : timeInvariant k A) (hB : timeInvariant k B) :
    timeInvariant k (A - B) := by
  intro t
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [mul_apply_eq_comp,sub_apply,map_sub,hA.apply,hB.apply]

lemma timeInvariant.add (hA : timeInvariant k A) (hB : timeInvariant k B) :
    timeInvariant k (A + B) := by
  intro t
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [mul_apply_eq_comp,add_apply,map_add,hA.apply,hB.apply]

lemma timeInvariant.smul (hA : timeInvariant k A) (w : ℂ) :
    timeInvariant k (w • A) := by
  intro t
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [mul_apply_eq_comp,smul_apply,map_smul,hA.apply]

lemma timeInvariant.one : timeInvariant k (1 : Kf d →L[ℂ] Kf d) :=
  fun _ => by rw [one_mul,mul_one]

lemma derivativePair_product (q : Matrix (Fin d) (Fin d) ℂ) (k : ℝ) (A B : Kf d →L[ℂ] Kf d) :
    derivativePair q k (ContinuousLinearMap.adjoint A * B) =
      conj (ck k) * ⟪A (xk q k),B (ek q k)⟫_ℂ := by
  rw [derivativePair,mul_apply_eq_comp,ContinuousLinearMap.adjoint_inner_right,
    map_smul,inner_smul_left (𝕜 := ℂ) (A (xk q k)) (B (ek q k))]

theorem derivativePair_skew (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0)
    (hA : timeInvariant k A) :
    derivativePair q k (ContinuousLinearMap.adjoint A) = -conj (derivativePair q k A) := by
  let e := ek q k
  let V := fun t => (swapBond d).Uf t k
  have h := hasDerivAt_Uf_ek hh h₀ ht k
  have h' := (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun t => A (V t e)) (A (ck k • xk q k)) 0 at h'
  have hc (t : ℝ) : A (V t e) = V t (A e) := congrArg (fun T => T e) (hA t)
  have hd := h'.inner ℂ h
  change HasDerivAt (fun t => ⟪A (V t e),V t e⟫_ℂ)
    (⟪A (V 0 e),ck k • xk q k⟫_ℂ + ⟪A (ck k • xk q k),V 0 e⟫_ℂ) 0 at hd
  have he (t : ℝ) : ⟪A (V t e),V t e⟫_ℂ = ⟪A e,e⟫_ℂ := by
    rw [hc]
    exact Bond.inner_Uf_Uf _ _ _ _ _
  have hzero : V 0 e = e := by rw [show V 0 = 1 from Bond.Uf_zero _ _,one_apply_eq_self]
  simp only [he,hzero] at hd
  have hx := hd.unique (hasDerivAt_const (0:ℝ) ⟪A e,e⟫_ℂ)
  rw [derivativePair,derivativePair,ContinuousLinearMap.adjoint_inner_right,inner_conj_symm (A (ek q k)) (ck k • xk q k)]
  exact eq_neg_of_add_eq_zero_right hx

lemma derivativePair_one_re (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (k : ℝ) :
    (derivativePair q k 1).re = 0 := by
  have h := derivativePair_skew hh h₀ ht (timeInvariant.one (k := k))
  rw [ContinuousLinearMap.adjoint_one] at h
  have he := congrArg Complex.re h
  rw [Complex.neg_re,Complex.conj_re] at he
  linarith

theorem derivativePair_dual (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0)
    (hA : timeInvariant k A) (hn : ‖A‖ ≤ 1) (b : ℝ) :
    (⟪ek q k,A (ek q k)⟫_ℂ).re + b*(derivativePair q k A).re ≤
      ∫ ω, Real.sqrt (1+b^2*ω^2) ∂Sk q k := by
  have hcf (t : ℝ) : charFun (Sk q k) t = ⟪ek q k,(swapBond d).Uf t k (ek q k)⟫_ℂ := by
    rw [(swapBond d).charFun_Sk ht]
    exact ((swapBond d).inner_ek_Uf ht k t).symm
  have hi := integrable_abs_of_ward (Ik_univ hh h₀ ht k) (Sk_ward hh h₀ ht k)
  have h := operator_moment_dual ((swapBond d).uGroup_Uf k) (ek q k) hn hA
    (tendsto_weak_deriv_ek hh h₀ ht k (A (ek q k))) hcf hi b
  rw [←Complex.conj_re, map_add, map_mul, Complex.conj_ofReal, map_mul,
    inner_conj_symm (ek q k) (A (ek q k)),inner_conj_symm (xk q k) (A (ek q k)),
    Complex.add_re,Complex.re_ofReal_mul] at h
  rw [derivativePair,inner_smul_left (𝕜 := ℂ) (xk q k)]
  exact h

variable (R : RectangleModule ι d a s) (hS : IsDefiningSU S) (ha₁ : 1 ≤ a) (ha : a < d)

lemma row_timeInvariant (hP : S.h = swapM) (u k : ℝ) :
    timeInvariant k ((R.realGate S hS ha.le ha₁ u).Tf k) :=
  Gate.Tf_Uf _ _ (realGate_sutherland R hS hP ha.le ha₁ u).telescopes k

theorem derivativePair_row (hP : S.h = swapM) (hs : 1 ≤ s) (hh : qᴴ = q)
    (h₀ : q ≠ 0) (ht : trace q = 0) (u k : ℝ) :
    let W := rowDenom a s u
    derivativePair q k ((R.realGate S hS ha.le ha₁ u).Tf k) =
      ((Dk k^2 * (2*u/W^2) * rowVariance d a s : ℝ) : ℂ) *
      (rowPhase k / (1-((1-1/W:ℝ):ℂ)*rowPhase k)) := by
  intro W
  have h := (rectangle_overlaps R hS hP ha.le ha₁ hs hh h₀ ht u k).2
  rw [derivativePair,inner_smul_left (𝕜 := ℂ) (xk q k),h,rowPhase_ck,
    Complex.ofReal_mul (Dk k^2 * _) _, Complex.ofReal_mul (Dk k^2) _,
    ←rowPhase_product]
  change _ * (((2*u*rowVariance d a s/W^2:ℝ):ℂ)*rowPhase k*(rowPhase k-1)/
    (1-((1-1/W:ℝ):ℂ)*rowPhase k)) = _
  rw [show 2*u*rowVariance d a s/W^2=2*u/W^2*rowVariance d a s by ring,Complex.ofReal_mul]
  ring

end Kpz.Profile.Optical
