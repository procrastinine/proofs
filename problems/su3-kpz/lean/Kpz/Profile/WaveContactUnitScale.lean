import Kpz.Profile.WaveContactUniform

/-!
# The moment at the first resolvent scale

For two neighbouring heights there is no need to sum over scales.
The trace of the positive resolvent product already controls the
whole inverse moment because of the gap of one half.
-/

noncomputable section

open Matrix Finset Kpz.CurrentBound

namespace Kpz.Profile.Scatter.Ward

open Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {Z R : Tensor ι d} {J : ℝ}


open Kpz.Experiment

variable [Nonempty ι] [NeZero d] {Y : Tensor ι d} {α δ y s : ℝ}

lemma Resolvent.product_trace (h : Resolvent Z R (imag J)) (hz : Zᴴ=Z)
    (hv : (flatten Z).IsHermitian) :
    (trace (trace (R*Rᴴ))).re = ∑ i, kernel (hv.eigenvalues i) J := by
  let B := flatten (R*Rᴴ)
  let A := flatten (Z*Z + (J:ℂ)^2 • 1)
  let f := fun i => (hv.eigenvalues i)^2+J^2
  have ha : inChargeBasis hv A = diagonal (fun i => (f i:ℂ)) := by
    unfold A
    rw [map_add,map_smul,map_one,map_mul,map_add,map_smul,map_one,map_mul,
      inChargeBasis_charge,diagonal_mul_diagonal]
    ext i j
    by_cases he : i=j
    · subst j
      simp [f,sq]
    simp [he]
  have hb : B*A=1 := by rw [show A = _ from rfl,show B = _ from rfl,← map_mul,
    h.product_inverse hz,map_one]
  have he := congrArg (inChargeBasis hv) hb
  rw [map_mul,ha,map_one] at he
  rw [← trace_flat,← inChargeBasis_trace hv, inverse_diagonal f he,trace_diagonal,
    Complex.re_sum]
  simp only [← Complex.ofReal_inv,Complex.ofReal_re,f,kernel]

lemma Pair.unit_scale (p : Pair Z Y α δ y) (hz : Zᴴ=Z) (h : Resolvent Z R (imag 1))
    (hα : s^2/2 ≤ α) (hy : |y| ≤ 2*s) (hd : (d:ℝ) ≤ s) :
    hn (trace R)^2 ≤ 10*Fintype.card ι := by
  have hs : 0 < s := (Nat.cast_pos.mpr (NeZero.pos d)).trans_le hd
  have he := p.imaginary_identity h hz
  have hh : y^2 ≤ (2*s)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hg := pow_le_pow_left₀ (Nat.cast_nonneg d) hd 2
  have hl : s^2/2 ≤ 1^2*(1^2+α)+δ^2 := by
    linarith only [hα,sq_nonneg δ]
  have hm := mul_le_mul_of_nonneg_right hl (sq_nonneg (hn (trace R)))
  have hu := mul_le_mul_of_nonneg_right
    (show y^2+1^2*(d:ℝ)^2 ≤ 5*s^2 by linarith only [hh,hg]) (Nat.cast_nonneg (Fintype.card ι))
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < s^2)).mp
  linarith only [hm,he,hu]

lemma trace_kernel (h : Resolvent Z R (imag 1)) (hz : Zᴴ=Z)
    (hv : (flatten Z).IsHermitian) (he : hn (trace R)^2 ≤ 10 * Fintype.card ι) :
    (∑ i, kernel (hv.eigenvalues i) 1) ≤ 4*Fintype.card ι := by
  rw [← h.product_trace hz hv]
  have hc := re_trace_le (1:Matrix ι ι ℂ) (trace (R*Rᴴ))
  rw [conjTranspose_one,Matrix.one_mul] at hc
  have ht := (h.partial_bound hz).trans he
  rw [one_pow,one_mul] at ht
  refine hc.trans (le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow,hn_sq,conjTranspose_one,Matrix.one_mul,trace_one,Complex.natCast_re]
  nlinarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (Fintype.card ι)),
    sq_nonneg (Fintype.card ι:ℝ)]

theorem Pair.inverse_distinct (p : Pair Z Y α δ y) (hz : Zᴴ=Z)
    (hα : s^2/2 ≤ α) (hy : |y| ≤ 2*s) (hd : (d:ℝ) ≤ s)
    (hv : (flatten Z).IsHermitian) (hu : IsUnit (flatten Z))
    (hg : ∀ i, 1/2 ≤ |hv.eigenvalues i|) :
    normalizedHS (Ring.inverse (flatten Z))^2 ≤ 20/(d:ℝ) := by
  obtain ⟨R,h⟩ := imaginary_exists hz (show (0:ℝ)<1 from zero_lt_one)
  have he := trace_kernel h hz hv (p.unit_scale hz h hα hy hd)
  rw [normalizedHS,div_pow,Real.sq_sqrt (by positivity),inverse_square hv hu,
    div_le_iff₀ (by positivity : 0 < (Fintype.card (ι × Fin d):ℝ))]
  refine (sum_le_sum fun i _ => kernel_lower (hg i)).trans ?_
  rw [← Finset.mul_sum,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤5)).trans_eq ?_
  field_simp [show (d:ℝ) ≠ 0 by exact_mod_cast NeZero.ne d]
  norm_num

end Kpz.Profile.Scatter.Ward
