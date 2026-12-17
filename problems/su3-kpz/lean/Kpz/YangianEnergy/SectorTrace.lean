import Kpz.YangianEnergy.SpinTrace
import Kpz.Yangian.PairSpectrum

/-!
# Positive weights of the pair decomposition

Each block of a commutator with a spectral multiplier is the
corresponding block of the spin difference times a scalar gap.
Splitting the trace of the double commutator accordingly isolates
the nonnegative weights, whose sum is twice the on-site variance.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

namespace SpinTrace

lemma ntr_ms {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    ntr (Aᴴ * A) = (ms A : ℂ) := by
  have h := ntr_conjTranspose (Aᴴ * A)
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Complex.star_def] at h
  exact (Complex.conj_eq_iff_re.mp h.symm).symm

variable {J : Type*} [Fintype J] (S : PairSpectrum V V J)

lemma split (A B : Two d) : ntr (Aᴴ * B) =
    ∑ j, ∑ k, ntr ((S.P j * A * S.P k)ᴴ * (S.P j * B * S.P k)) := by
  have e (j k) : ntr ((S.P j * A * S.P k)ᴴ * (S.P j * B * S.P k)) =
      ntr (Aᴴ * S.P j * B * S.P k) := by
    rw [conjTranspose_mul, conjTranspose_mul,S.herm,S.herm,mul_assoc,ntr_mul_comm (S.P k)]
    simp only [← mul_assoc]
    rw [mul_assoc _ (S.P k), S.idem, mul_assoc Aᴴ (S.P j), S.idem]
  simp only [e, ← ntr_sum, ← Finset.mul_sum, ← Finset.sum_mul, S.complete,
    mul_one]

lemma comm_eig {X : Two d} (u : J → ℂ)
    (hl : ∀ j, S.P j * X = u j • S.P j)
    (hr : ∀ j, X * S.P j = u j • S.P j) (Y : Two d) (j k : J) :
    S.P j * adM Y X * S.P k = (u k-u j) • (S.P j * Y * S.P k) := by
  rw [ad_apply, mul_sub, sub_mul, mul_assoc _ (Y*X), mul_assoc Y, hr k, mul_smul_comm,
    mul_smul_comm, ← mul_assoc (S.P j) Y, ← mul_assoc (S.P j) X, hl j, smul_mul_assoc,
    smul_mul_assoc, sub_smul]

lemma weighted (Y : Two d) (hy : Yᴴ = Y) (u : J → ℂ) :
    ntr (adM Y (adM Y (coupling V)) * S.op u) =
      ∑ j, ∑ k, ((S.x j:ℂ)-S.x k) * (u j-u k) * ms (S.P j * Y * S.P k) := by
  have hh : (adM Y (coupling V))ᴴ = -adM Y (coupling V) := by
    simp only [ad_apply, coupling, conjTranspose_sub, conjTranspose_mul,
      conjTranspose_sum, conjTranspose_kronecker, V.herm, hy, neg_sub]
  have e : -ntr (adM Y (coupling V) * adM Y (S.op u)) =
      ntr ((adM Y (coupling V))ᴴ * adM Y (S.op u)) := by
    rw [hh, neg_mul]
    simp [ntr]
  rw [ntr_ad, e, split S]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [comm_eig S (X := coupling V) (fun j => (S.x j:ℂ)) S.eig_left S.eig, comm_eig S u (S.op_left u)
      (S.op_right u), conjTranspose_smul, star_sub, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm,
      ntr_smul, ntr_smul, ntr_ms]
  ring

lemma mass [NeZero d] (v : Fin N → ℝ) :
    ∑ j, ∑ k, ms (S.P j * contrast (V.act v) * S.P k) = 2 * ms (V.act v) := by
  have e := split S (contrast (V.act v)) (contrast (V.act v))
  rw [← Complex.ofReal_inj]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ofNat, ← ntr_ms]
  rw [← e]
  simp only [contrast_apply, conjTranspose_sub,
    conjTranspose_kronecker, V.act_herm, conjTranspose_one, sub_mul, mul_sub, ntr_sub,
    ntr_pair, mul_one, one_mul, ntr_one, V.ntr_act, mul_zero]
  ring

lemma positive [NeZero d] (v : Fin N → ℝ) (hv : V.act v ≠ 0) :
    ∃ j k, 0 < ms (S.P j * contrast (V.act v) * S.P k) := by
  by_contra! h
  have hn := Finset.sum_nonpos (s := univ) fun j _ =>
    Finset.sum_nonpos (s := univ) fun k _ => h j k
  rw [mass S] at hn
  exact (mul_pos (by norm_num) (ms_pos hv)).not_ge hn

end SpinTrace
end Kpz.Yangian
