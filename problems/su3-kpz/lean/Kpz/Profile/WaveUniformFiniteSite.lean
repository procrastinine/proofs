module

public import Kpz.Profile.WaveUniformSite
public import Kpz.Profile.WaveUniformHolomorphic

/-!
# Holomorphic transport by a finite list of lines

The argument of a single exponential can be any holomorphic
function which vanishes at zero and is imaginary on the diameter.
Its derivative fixes the real coefficient of the centred line
projection. The generator of a product is the sum of those
projections, even when the lines are correlated.
-/

@[expose] public section

noncomputable section

open Matrix Set

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {n m : ℕ} {R : ℝ}

theorem Holomorphic.mul {W Z : ℂ → SquareMatrix n} {A B : SquareMatrix n}
    (h : Holomorphic W A R) (k : Holomorphic Z B R) :
    Holomorphic (fun z => W z * Z z) (A+B) R where
  regular i j := by
    simp only [Matrix.mul_apply]
    exact ContDiffOn.sum (fun p _ => (h.regular i p).mul (k.regular p j))
  centre := by rw [h.centre,k.centre,mul_one]
  derivative i j := by
    have hd := HasDerivAt.fun_sum (u := Finset.univ) fun p _ =>
      (h.derivative i p).fun_mul (k.derivative p j)
    rw [show ∑ p, (((Complex.I * R) • A) i p * Z 0 p j +
        W 0 i p * ((Complex.I * R) • B) p j) = ((Complex.I * R) • (A+B)) i j from by
      rw [Finset.sum_add_distrib,← Matrix.mul_apply,← Matrix.mul_apply,h.centre,k.centre,
        Matrix.mul_one,Matrix.one_mul,smul_add,Matrix.add_apply]] at hd
    simpa only [Matrix.mul_apply] using hd
  determinant z hz := by rw [det_mul,h.determinant z hz,k.determinant z hz,mul_one]
  diameter t ht := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (W t)ᴴ (W t),
      h.diameter t ht,Matrix.mul_one,k.diameter t ht]

namespace RankOne

structure Argument (R : ℝ) where
  value : ℂ → ℂ
  slope : ℝ
  measurable : Measurable value
  regular : ContDiffOn ℂ 1 value Arc.lower
  zero : value 0 = 0
  derivative : HasDerivAt value (Complex.I * R * slope) 0
  diameter : ∀ t : ℝ, |t| ≤ 1 → (value t).re = 0

def Argument.shift (R a l : ℝ) (ha : |a*R| < 1) : Argument R where
  value z := Complex.I * R * l * z / (1 - (a*R:ℝ) * z)
  slope := l
  measurable := by fun_prop
  regular := by
    apply ContDiffOn.div (by fun_prop) (by fun_prop)
    intro z hz
    have he : ‖((a*R:ℝ):ℂ)*z‖ < 1 := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      have hz' : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz.1
      exact (mul_le_of_le_one_right (abs_nonneg _) hz').trans_lt ha
    exact sub_ne_zero.mpr (by intro hk; rw [← hk,norm_one] at he; exact lt_irrefl _ he)
  zero := by simp
  derivative := by
    have h := hasDerivAt_id' (0:ℂ)
    have hd := (h.const_mul (Complex.I * R * l)).div
      ((h.const_mul ((a*R:ℝ):ℂ)).const_sub 1) (by simp)
    simpa only [mul_zero,sub_zero,mul_one,zero_mul,one_pow,div_one] using! hd
  diameter t _ := by
    have he : Complex.I * R * l * t / (1 - ((a*R:ℝ):ℂ)*t) =
        Complex.I * ((R*l*t / (1 - a*R*t):ℝ):ℂ) := by
      push_cast
      ring
    rw [he,Complex.I_mul_re,Complex.ofReal_im,neg_zero]

def centered (v : Ray n) := v*vᴴ - (n:ℂ)⁻¹ • (1 : SquareMatrix n)

def generator (z : Argument R) (v : Ray n) := (z.slope:ℂ) • centered v

theorem site_analytic (hn : 0 < n) (z : Argument R) {v : Ray n} (hv : vᴴ * v = 1) :
    Holomorphic (fun w => site v (z.value w)) (generator z v) R where
  regular i j := by
    simp only [site,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    exact (z.regular.neg.div_const _).cexp.mul
      (contDiffOn_const.add ((z.regular.cexp.sub contDiffOn_const).mul contDiffOn_const))
  centre := by rw [z.zero,site_zero]
  derivative i j := by
    have h := (z.derivative.neg.div_const (n:ℂ)).cexp.fun_mul
      ((((z.derivative.cexp.sub_const 1).mul_const ((v*vᴴ) i j))).const_add
        ((1 : SquareMatrix n) i j))
    simp only [site,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,generator,centered,Matrix.sub_apply]
    convert h using 1
    simp [z.zero]
    ring
  determinant _ _ := site_det hn hv _
  diameter t ht := site_unitary hv _ (z.diameter t ht)

def row (z : Fin m → Argument R) (v : Fin m → Ray n) (w : ℂ) :=
  (List.ofFn fun i => site (v i) ((z i).value w)).prod

def source (z : Fin m → Argument R) (v : Fin m → Ray n) :=
  ∑ i, generator (z i) (v i)

theorem row_analytic (hn : 0 < n) (z : Fin m → Argument R) {v : Fin m → Ray n}
    (hv : ∀ i, (v i)ᴴ * v i = 1) : Holomorphic (row z v) (source z v) R := by
  induction m with
  | zero =>
    unfold row
    simp only [source,List.ofFn_zero,List.prod_nil,Finset.univ_eq_empty,Finset.sum_empty]
    exact ⟨fun _ _ => contDiffOn_const,rfl,
      fun i j => by simpa using (hasDerivAt_const (0:ℂ) ((1 : SquareMatrix n) i j)),
      fun _ _ => det_one,fun _ _ => by simp⟩
  | succ m ih =>
    have h := (site_analytic hn (z 0) (hv 0)).mul
      (ih (fun i => z i.succ) (v := fun i => v i.succ) fun i => hv i.succ)
    unfold row at h ⊢
    simpa only [source,List.ofFn_succ,List.prod_cons,Fin.sum_univ_succ] using h

lemma project_pair (v w : Ray n) :
    trace ((v * vᴴ) * (w * wᴴ)) = (mass v w : ℂ) := by
  rw [← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc wᴴ v vᴴ,
    Matrix.mul_assoc (wᴴ * v),trace_mul_comm,trace_fin_one]
  rw [← mass_gram,conjTranspose_mul,conjTranspose_conjTranspose]

lemma centered_pair (hn : 0 < n) {v w : Ray n} (hv : vᴴ * v = 1) (hw : wᴴ * w = 1) :
    trace (centered v * centered w) = ((mass v w - (n:ℝ)⁻¹:ℝ):ℂ) := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hv' : trace (v * vᴴ) = 1 := by rw [trace_mul_comm,hv,trace_fin_one,one_apply_eq]
  have hw' : trace (w * wᴴ) = 1 := by rw [trace_mul_comm,hw,trace_fin_one,one_apply_eq]
  rw [centered,centered,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,trace_sub,trace_smul,
    smul_eq_mul,trace_one,Fintype.card_fin,project_pair,hv',hw',Complex.ofReal_sub,
    Complex.ofReal_inv,Complex.ofReal_natCast]
  field_simp
  ring

lemma generator_pair (hn : 0 < n) (z y : Argument R) {v w : Ray n}
    (hv : vᴴ * v = 1) (hw : wᴴ * w = 1) :
    (trace (generator z v * generator y w)).re =
      z.slope * y.slope * (mass v w - (n:ℝ)⁻¹) := by
  rw [generator,generator,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul,centered_pair hn hv hw,← Complex.ofReal_mul,
    ← Complex.ofReal_mul,Complex.ofReal_re,mul_assoc]

lemma source_square (hn : 0 < n) (z : Fin m → Argument R) {v : Fin m → Ray n}
    (hv : ∀ i, (v i)ᴴ * v i = 1) :
    (trace (source z v * source z v)).re =
      ∑ i, ∑ j, (z i).slope * (z j).slope * (mass (v i) (v j) - (n:ℝ)⁻¹) := by
  simp only [source,Matrix.sum_mul,Matrix.mul_sum,trace_sum,Complex.re_sum,
    generator_pair hn _ _ (hv _) (hv _)]
  rw [Finset.sum_comm]

end RankOne

end Kpz.Profile.UniformColour.Certificate.Angular
