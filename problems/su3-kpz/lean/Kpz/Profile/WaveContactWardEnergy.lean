import Kpz.Profile.WaveContactWardTrace

/-!
# Recovering the full resolvent moment from its site trace

A transposition of the site gives a Gramian term and two cross terms.
The reduction inequality bounds the first term by the squared norm of
a partial trace. The two remaining terms are complex conjugates, so
the estimate of the imaginary part costs at most one more such norm.
-/

noncomputable section

open Matrix Finset Kpz.CurrentBound

namespace Kpz.Profile.Scatter.Ward

open Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {Z R : Tensor ι d} {J : ℝ}


variable [Nonempty ι] [NeZero d]

private lemma reduction_normal (h : Rᴴ*R=R*Rᴴ) :
    (trace (trace (reverseGram R*(R*Rᴴ)))).re ≤ hn (trace (R*Rᴴ))^2 := by
  have ht : trace ((Rᵀ)ᴴ * Rᵀ) = trace (R*Rᴴ) := by
    simpa only [reverseGram,trace_transpose] using trace_reverseGram h
  have hs : (trace (R*Rᴴ))ᴴ = trace (R*Rᴴ) := by
    rw [← trace_star,conjTranspose_mul,conjTranspose_conjTranspose]
  have he := reduction Rᵀ R
  rw [ht] at he
  rw [hn_sq,hs]
  exact he

private lemma trace_pair (W K R : Tensor ι d) (hK : Kᴴ = K)
    (he : (2*imag J) • W = (2*imag J) • K -
      scalar (Fin d) ((trace R)ᴴ) * R + Rᴴ * scalar (Fin d) (trace R)) :
    J * hn (flatten K)^2 = J * (trace (trace (W*K))).re +
      (trace ((trace R)ᴴ * trace (R*K))).im := by
  have hm := congrArg (fun A : Tensor ι d => trace (trace (A*K))) he
  rw [Matrix.smul_mul,Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,
    Matrix.mul_assoc (scalar (Fin d) ((trace R)ᴴ)),trace_add,trace_add,
    trace_interchange (Rᴴ * scalar (Fin d) (trace R)) K,
    ← Matrix.mul_assoc K] at hm
  simp only [trace_smul,trace_sub,trace_scalar_mul,trace_mul_scalar,smul_eq_mul] at hm
  have hg : (trace (trace (K*K))).re = hn (flatten K)^2 := by
    simpa only [hK] using trace_gram K
  have hv : trace (trace (K*Rᴴ)*trace R) = star (trace ((trace R)ᴴ * trace (R*K))) := by
    rw [← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,
      ← trace_star,conjTranspose_mul,hK]
  rw [hv] at hm
  have hi := congrArg Complex.im hm
  simp only [imag,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,show Complex.re 2 = 2 from rfl,show Complex.im 2 = 0 from rfl,Complex.add_im,
    Complex.sub_im,Complex.star_def,Complex.conj_im,zero_mul,mul_zero,sub_zero,add_zero,
    zero_add,mul_one,hg] at hi
  linarith only [hi]

theorem Resolvent.full_bound (h : Resolvent Z R (imag J)) (hz : Zᴴ=Z)
    (hl : Brackets Z Z) (hj : 1 ≤ J) :
    J^2 * hn (flatten (R*Rᴴ))^2 ≤ 2*hn (trace R)^2 := by
  have hj₀ := zero_lt_one.trans_le hj
  have hg := trace_pair _ _ _ (by rw [conjTranspose_mul,conjTranspose_conjTranspose])
    (h.gram hz hl)
  have hr := mul_le_mul_of_nonneg_left (reduction_normal (h.normal hz hj₀)) (sq_nonneg J)
  have ht := h.partial_bound hz
  have hp : hn (trace (R*Rᴴ)) ≤ hn (trace R) := by
    apply le_of_sq_le_sq _ (hn_nonneg _)
    exact (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hj)).trans ht
  have he := (h.cross_bound hz hj₀).trans hp
  have hm := mul_le_mul_of_nonneg_left he (hn_nonneg (trace R))
  have hb := mul_le_mul_of_nonneg_left (trace_imaginary (trace R) (trace (R*(R*Rᴴ)))) hj₀.le
  linarith only [congrArg (fun x : ℝ => J*x) hg,hr,ht,hm,hb]

end Kpz.Profile.Scatter.Ward
