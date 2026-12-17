import Kpz.ThermalState.GibbsNorm
import Kpz.ThermalTransport.Volume

/-!
# Moments of a perturbation from two energy bases

The first two moments of the difference of Hermitian matrices in
either Gibbs state can be computed from the overlap of their two
spectral resolutions. No simultaneous diagonalization is required.
-/

noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.ThermalState

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {H K : Matrix ι ι ℂ}

structure EnergyBasis (H : Matrix ι ι ℂ) where
  U : Matrix ι ι ℂ
  r : ι → ℝ
  left : Uᴴ * U = 1
  right : U * Uᴴ = 1
  repr : H = U * diagonal (fun i => (r i:ℂ)) * Uᴴ

namespace EnergyBasis

theorem exists_basis (hH : Hᴴ = H) : Nonempty (EnergyBasis H) := by
  have h : H.IsHermitian := hH
  refine ⟨h.eigenvectorUnitary,h.eigenvalues,mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.2,
    mem_unitaryGroup_iff.mp h.eigenvectorUnitary.2,?_⟩
  exact h.spectral_theorem

variable (A : EnergyBasis H) (B : EnergyBasis K)

def logZ (H : Matrix ι ι ℂ) := Real.log (partition H 1).re

def prob (i : ι) := Real.exp (-A.r i - logZ H)

def overlap (i j : ι) := Complex.normSq ((A.Uᴴ * B.U) i j)

def gap (i j : ι) := B.r j - A.r i

lemma overlap_swap (i j : ι) : B.overlap A j i = A.overlap B i j := by
  have h := congrArg (fun M : Matrix ι ι ℂ => M i j)
    (show (B.Uᴴ*A.U)ᴴ = A.Uᴴ*B.U by rw [conjTranspose_mul,conjTranspose_conjTranspose])
  change (B.Uᴴ*A.U)ᴴ i j = _ at h
  rw [conjTranspose_apply,Complex.star_def] at h
  rw [overlap,overlap,← h,Complex.normSq_conj]

lemma diagonal_weight :
    weight H 1 = A.U * diagonal (fun i => (Real.exp (-A.r i) : ℂ)) * A.Uᴴ := by
  have hu : IsUnit A.U := ⟨⟨A.U,A.Uᴴ,A.right,A.left⟩,rfl⟩
  have he : -H = A.U * diagonal (fun i => ((-A.r i:ℝ):ℂ)) * A.U⁻¹ := by
    rw [Matrix.inv_eq_left_inv A.left]
    conv_lhs => arg 1; rw [A.repr]
    simp only [Complex.ofReal_neg,←diagonal_neg,mul_neg,neg_mul]
  rw [weight,one_smul,he, Matrix.exp_conj _ _ hu,Matrix.inv_eq_left_inv A.left,
    Matrix.exp_diagonal]
  simp only [Pi.exp_def,← Complex.exp_eq_exp_ℂ,← Complex.ofReal_exp]

lemma block (i j : ι) : (A.Uᴴ * (K-H) * B.U) i j =
    (A.gap B i j:ℂ) * (A.Uᴴ * B.U) i j := by
  have ha : A.Uᴴ * H = diagonal (fun i => (A.r i:ℂ)) * A.Uᴴ := by
    conv_lhs => rhs; rw [A.repr]
    rw [← mul_assoc,← mul_assoc,A.left,one_mul]
  have hb : K * B.U = B.U * diagonal (fun i => (B.r i:ℂ)) := by
    conv_lhs => lhs; rw [B.repr]
    rw [mul_assoc _ B.Uᴴ,B.left,mul_one]
  rw [mul_sub,sub_mul,ha,mul_assoc _ K,hb,← mul_assoc,
    mul_assoc (diagonal _),Matrix.sub_apply,mul_diagonal,diagonal_mul,gap,
    Complex.ofReal_sub,sub_mul,mul_comm ((B.r j):ℂ)]

variable [Nonempty ι]

lemma expectation (hh : Hᴴ = H) (X : Matrix ι ι ℂ) :
    (gibbs H 1 X).re = ∑ i, A.prob i * ((A.Uᴴ * X * A.U) i i).re := by
  have he : (((partition H 1).re:ℝ):ℂ) = partition H 1 := Complex.ext rfl
    (partition_im _ 1 hh).symm
  rw [gibbs,← he,Complex.div_ofReal_re, A.diagonal_weight,
    mul_assoc (A.U * diagonal _),mul_assoc A.U,trace_mul_comm,mul_assoc (diagonal _)]
  simp only [trace,diag_apply,diagonal_mul,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Finset.sum_div,
    prob,Real.exp_sub,logZ,Real.exp_log (partition_pos _ 1 hh)]
  exact sum_congr rfl fun _ _ => by ring

lemma cross (hh : Hᴴ = H) (X Y : Matrix ι ι ℂ) :
    (gibbs H 1 (X*Yᴴ)).re =
      ∑ i, ∑ j, A.prob i * ((A.Uᴴ * X * B.U) i j * conj ((A.Uᴴ * Y * B.U) i j)).re := by
  have e : A.Uᴴ * (X*Yᴴ) * A.U = (A.Uᴴ * X * B.U)*(A.Uᴴ * Y * B.U)ᴴ := by
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,mul_assoc]
    rw [← mul_assoc B.U,B.right,one_mul]
  rw [A.expectation hh,e]
  exact sum_congr rfl fun i _ => by
    rw [Matrix.mul_apply,Complex.re_sum,Finset.mul_sum]
    simp only [conjTranspose_apply,Complex.star_def]

lemma mass (hh : Hᴴ = H) :
    ∑ i, ∑ j, A.prob i * A.overlap B i j = 1 := by
  have h := A.cross B hh 1 1
  simpa only [conjTranspose_one,one_mul,mul_one,gibbs_one _ _ hh,Complex.one_re,
    Complex.mul_conj,Complex.ofReal_re,overlap] using h.symm

lemma mean (hh : Hᴴ = H) :
    (gibbs H 1 (K-H)).re =
      ∑ i, ∑ j, A.prob i * A.gap B i j * A.overlap B i j := by
  have h := A.cross B hh (K-H) 1
  simp only [conjTranspose_one,mul_one,A.block B,mul_assoc,Complex.mul_conj,
    ← Complex.ofReal_mul,Complex.ofReal_re,overlap] at h ⊢
  exact h

lemma square (hh : Hᴴ = H) (hk : Kᴴ = K) :
    (gibbs H 1 ((K-H)*(K-H))).re =
      ∑ i, ∑ j, A.prob i * A.gap B i j ^ 2 * A.overlap B i j := by
  have h := A.cross B hh (K-H) (K-H)
  simp only [conjTranspose_sub,hk,hh,A.block B,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_mul,Complex.normSq_ofReal,overlap,sq] at h ⊢
  simpa only [mul_assoc] using h

end EnergyBasis
end Kpz.ThermalState
