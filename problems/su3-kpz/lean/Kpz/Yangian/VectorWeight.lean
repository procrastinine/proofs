import Kpz.Yangian.AdjointNode

/-!
# Orthogonality and nonvanishing of single lowerings

The trace pairing detects the projection of one matrix of weight
vectors onto another. In particular, weight mismatch makes the
pairing vanish. For any weight with positive pairing against a root,
the corresponding lowering does not kill a nonzero vector.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian.RootBasis

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type*} [Fintype I] [Fintype J] {R : RootBasis V I J}
    {x y : One d} {ν η : I → ℝ}

def rootWeight (R : RootBasis V I J) (i : J) : I → ℝ := fun a => R.w a i

def HasWeight (R : RootBasis V I J) (x : One d) (ν : I → ℝ) : Prop :=
  ∀ a, R.H a * x = (ν a : ℂ) • x

namespace HasWeight

lemma lower (hx : R.HasWeight x ν) (i : J) :
    R.HasWeight (R.F i * x) (ν - R.rootWeight i) := by
  intro a
  have he := R.eig_lower a i
  rw [ad_apply,sub_eq_iff_eq_add] at he
  rw [← mul_assoc, he,add_mul,smul_mul_assoc,mul_assoc,hx,mul_smul_comm]
  simp only [Pi.sub_apply,rootWeight,Complex.ofReal_sub, sub_smul,neg_smul]
  abel

lemma linear (hx : R.HasWeight x ν) (u : I → ℝ) :
    R.linearH u * x = (↑(∑ a, u a * ν a) : ℂ) • x := by
  rw [linearH,Finset.sum_mul,Complex.ofReal_sum,Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_mul_assoc,hx a,Complex.ofReal_mul,smul_smul]

theorem orthogonal (hx : R.HasWeight x ν) (hy : R.HasWeight y η) (hne : ν ≠ η) :
    xᴴ * y = 0 := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
  have he : (ν a : ℂ) • (xᴴ * y) = (η a : ℂ) • (xᴴ * y) := by
    calc
      _ = (R.H a * x)ᴴ * y := by
        rw [hx,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,smul_mul_assoc]
      _ = _ := by rw [conjTranspose_mul,R.herm,mul_assoc,hy,mul_smul_comm]
  rw [← sub_eq_zero,← sub_smul] at he
  exact (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (by exact_mod_cast ha))

theorem lower_ne_zero (hx : R.HasWeight x ν) (hne : x ≠ 0) (hV : 0 < V.cT)
    {i : J} (hi : R.E i ≠ 0) (hp : 0 < ∑ a, R.w a i * ν a) : R.F i * x ≠ 0 := by
  intro hz
  have he := congrArg (fun X : One d => ntr (xᴴ * (X * x))) (R.coroot_formula i)
  have hd : xᴴ * (adM (R.E i) (R.F i) * x) = -((R.E i * x)ᴴ * (R.E i * x)) := by
    rw [ad_apply, sub_mul, mul_assoc, hz, mul_zero,zero_sub,mul_neg,mul_assoc,
      RootBrackets.F,← mul_assoc,← conjTranspose_mul]
  simp only [smul_mul_assoc,mul_smul_comm,hd,hx.linear,ntr_smul] at he
  have ht := congrArg Complex.re he
  rw [← neg_one_smul ℂ ((R.E i * x)ᴴ * (R.E i * x)),ntr_smul,
    neg_one_mul,Complex.re_ofReal_mul,Complex.neg_re,Complex.mul_re,
    Complex.re_ofReal_mul] at ht
  have hin : (ntr (R.F i * R.E i)).im = 0 := norm_im _
  rw [hin,zero_mul,sub_zero] at ht
  have hle := mul_nonpos_of_nonneg_of_nonpos hV.le
    (neg_nonpos.mpr (re_ntr_conjTranspose_mul_self_nonneg (R.E i * x)))
  have hgt := mul_pos (re_ntr_conjTranspose_mul_self_pos (R.E i) hi)
    (mul_pos hp (re_ntr_conjTranspose_mul_self_pos x hne))
  rw [ht] at hle
  exact (not_lt_of_ge hle) hgt

end HasWeight

end Kpz.Yangian.RootBasis
