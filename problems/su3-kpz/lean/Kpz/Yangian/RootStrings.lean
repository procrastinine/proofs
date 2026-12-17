import Kpz.Yangian.AlternatingHighest
import Kpz.Yangian.Tracial

/-!
# Root additions and subtractions from the norm identity

Commuting a raising operator past its adjoint gives an exact
difference of squared norms on any root vector. The sign of the
root pairing therefore forces a nonzero bracket, and hence the
existence of the corresponding sum or difference root.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian.RootBasis

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type*} [Fintype I] [Fintype J] {R : RootBasis V I J}

lemma ad_pair (A B : One d) :
    ntr (Bᴴ * adM Aᴴ (adM A B)) = ntr ((adM A B)ᴴ * adM A B) := by
  have he : (adM A B)ᴴ = -adM Aᴴ Bᴴ := by
    rw [ad_apply,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,ad_apply,neg_sub]
  rw [he,neg_mul,← neg_one_smul ℂ (_ * _),ntr_smul,neg_one_mul,ntr_ad,neg_neg]

theorem norm_identity (R : RootBasis V I J) (i j : J) :
    V.cT * (ms (adM (R.F i) (R.E j)) - ms (adM (R.E i) (R.E j))) =
      ms (R.E i) * (R.values (R.rootWeight i) j * ms (R.E j)) := by
  have he := congrArg (fun X => adM X (R.E j)) (R.coroot_formula i)
  change adM _ _ = adM _ _ at he
  rw [ad_smul_left,ad_smul_left,R.linearH_eig,ad_bracket] at he
  have hp := congrArg (fun X => ntr ((R.E j)ᴴ * X)) he
  have h1 := ad_pair (R.F i) (R.E j)
  rw [show (R.F i)ᴴ = R.E i from conjTranspose_conjTranspose _] at h1
  have h2 : ntr ((R.E j)ᴴ * adM (R.F i) (adM (R.E i) (R.E j))) = _ :=
    ad_pair (R.E i) (R.E j)
  simp only [mul_smul_comm,mul_sub,ntr_smul,ntr_sub,h1,h2] at hp
  have eq := congrArg Complex.re hp
  rw [← mul_sub,Complex.re_ofReal_mul,Complex.sub_re,Complex.mul_re,Complex.re_ofReal_mul,
    show (ntr (R.F i * R.E i)).im = 0 from norm_im _,zero_mul,sub_zero] at eq
  exact eq

lemma add_of_negative (hV : 0 < V.cT) {i j : J} (hi : R.E i ≠ 0) (hj : R.E j ≠ 0)
    (hp : R.values (R.rootWeight i) j < 0) : ∃ k, R.N i j k ≠ 0 := by
  by_contra! hn
  have hz : adM (R.E i) (R.E j) = 0 := by
    rw [R.raise]
    simp only [hn,Complex.ofReal_zero,zero_smul,Finset.sum_const_zero]
  have he := R.norm_identity i j
  rw [hz,ms_zero,sub_zero] at he
  exact (not_lt_of_ge (mul_nonneg hV.le (ms_nonneg _)))
    (he.symm ▸ mul_neg_of_pos_of_neg (ms_pos hi) (mul_neg_of_neg_of_pos hp (ms_pos hj)))

lemma sub_of_positive (hV : 0 < V.cT) {i j : J} (hi : R.E i ≠ 0) (hj : R.E j ≠ 0)
    (hp : 0 < R.values (R.rootWeight i) j) {g : J → ℝ}
    (hg : R.Weight g) (hb : ∀ k, 0 ≤ g k) (hlt : g i < g j) : ∃ k, R.N i k j ≠ 0 := by
  by_contra! hn
  have hz (k : J) : R.N j k i = 0 := by
    by_contra h
    linarith [hg j k i h,hb k]
  have hzero : adM (R.F i) (R.E j) = 0 := by
    rw [RootBrackets.F,R.mixed i j (ne_of_apply_ne _ hlt.ne)]
    simp only [hn,hz,Complex.ofReal_zero,zero_smul,zero_add,Finset.sum_const_zero]
  have he := R.norm_identity i j
  rw [hzero,ms_zero,zero_sub] at he
  have hle := mul_nonpos_of_nonneg_of_nonpos hV.le
    (neg_nonpos.mpr (ms_nonneg (adM (R.E i) (R.E j))))
  rw [he] at hle
  exact (not_lt_of_ge hle) (mul_pos (ms_pos hi) (mul_pos hp (ms_pos hj)))

lemma weight_add {i j k : J} (h : R.N i j k ≠ 0) :
    R.rootWeight k = R.rootWeight i + R.rootWeight j := by
  funext a
  exact R.additive a i j k h

lemma add_at (hV : 0 < V.cT) (hinj : Function.Injective R.rootWeight) {i j k : J}
    (hi : R.E i ≠ 0) (hj : R.E j ≠ 0) (hp : R.values (R.rootWeight i) j < 0)
    (hk : R.rootWeight k = R.rootWeight i + R.rootWeight j) : R.N i j k ≠ 0 := by
  obtain ⟨l,hl⟩ := add_of_negative hV hi hj hp
  have he := hinj ((weight_add hl).trans hk.symm)
  exact he ▸ hl

end Kpz.Yangian.RootBasis
