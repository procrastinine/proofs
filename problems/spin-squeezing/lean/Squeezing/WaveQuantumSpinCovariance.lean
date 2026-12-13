module

public import Squeezing.WaveQuantumSpinBasis

@[expose] public section

/-!
# The collective norm from localized responses
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open WaveLocalization Filter
open scoped Topology InnerProductSpace
open Complex (I)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι] {A : Spins ι (E →L[ℂ] E)} {G : Bonds ι}
variable {s t ε K : ℝ}

open DiffuseSpin (Schur len)
variable {e : HilbertBasis (Config ι) ℂ E} {B : ℝ}

def covarianceForm (x y : E) : ℝ := (⟪x,y⟫_ℂ).re

omit [CompleteSpace E] in
theorem covariance_symm (x y : E) : covarianceForm x y = covarianceForm y x := by
  rw [covarianceForm,covarianceForm,←inner_conj_symm y x]
  exact Complex.conj_re _

omit [CompleteSpace E] in
theorem covariance_difference (x y z w : E) :
    covarianceForm (x-y) (z-w) = covarianceForm x z - covarianceForm x w -
      covarianceForm y z + covarianceForm y w := by
  simp only [covarianceForm,inner_sub_left,inner_sub_right,Complex.sub_re]
  ring

def collectiveVector (x : ι → E) (a : ι → ℝ) := ∑ i, (a i:ℂ) • x i

omit [CompleteSpace E] in
theorem collective_norm (x : ι → E) (a : ι → ℝ) :
    ‖collectiveVector x a‖^2 = ∑ i, ∑ j, a i*covarianceForm (x i) (x j)*a j := by
  have he (v : E) : ‖v‖^2 = (⟪v,v⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,←Complex.ofReal_pow,Complex.ofReal_re]
  rw [he]
  simp only [collectiveVector,sum_inner,inner_sum,inner_smul_left,inner_smul_right,
    Complex.re_sum,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,covarianceForm]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [show (⟪x j,x i⟫_ℂ).re = (⟪x i,x j⟫_ℂ).re from covariance_symm _ _]
  ring

omit [CompleteSpace E] in
theorem collective_le {x : ι → E} {b : ι → ι → ℝ}
    (h0 : ∀ i, coeff e (x i) 0 = 0) (hb : Schur b B)
    (hx : ∀ i j, Excitation j (coeff e (x i)) (b i j)) (a : ι → ℝ) :
    ‖collectiveVector x a‖^2 ≤ (B*len a)^2 := by
  rw [collective_norm]
  have hh := vacuum_collective h0 hb hx a
  simp only [covariance,basis_inner] at hh
  exact (le_abs_self _).trans hh

variable [PseudoMetricSpace ι] {C d p : ℝ}

theorem Physical.excitation (h : Physical s A) (hpol : Polarized A e)
    (hg : Symmetric G) (g : Growth ι C d) (hp : d < p) (hk : 0 ≤ K)
    (hG : Majorized G (kernel p) K) (ht : 0 ≤ t) (i j : ι) (a : Axis) :
    Excitation j (coeff e (solution s G A t i a (e 0)))
      (4*Real.exp (speed K (budget C d p)*t)*kernel p i j) := by
  apply hpol.excitation (h.hermitian j .x)
  apply h.commutator hg g hp hk hG j _ (pin_norm _) _ ht
  intro l hlj b
  apply pin_commutes (h.hermitian l b)
  exact sub_eq_zero.mp (h.separate _ _ hlj b .x)

omit [CompleteSpace E] in
theorem spatial_covariance {x y : E} (g : Growth ι C d) (hp : d < p)
    (h0 : coeff e x 0 = 0) (i j : ι)
    (hx : ∀ k, Excitation k (coeff e x) (K*kernel p i k))
    (hy : ∀ k, Excitation k (coeff e y) (B*kernel p j k))
    (hk : 0 ≤ K) (hb : 0 ≤ B) :
    |covarianceForm x y| ≤ K*B*convolution C d p*kernel p i j := by
  rw [covarianceForm,←basis_inner e]
  apply (Complex.abs_re_le_norm _).trans
  apply (vacuum_covariance h0 hx hy).trans
  rw [mul_assoc (K*B)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (g.convolve hp i j) (mul_nonneg hk hb))
  rw [conv,mul_sum]
  exact le_of_eq (sum_congr rfl fun k _ => by rw [kernel_symm p j k]; ring)

theorem Physical.spatial_covariance (h : Physical s A) (hpol : Polarized A e)
    (hg : Symmetric G) (g : Growth ι C d) (hp : d < p) (hk : 0 ≤ K)
    (hG : Majorized G (kernel p) K) (ht : 0 ≤ t) (i j : ι) (a b : Axis)
    (h0 : coeff e (solution s G A t i a (e 0)) 0 = 0) :
    |covarianceForm (solution s G A t i a (e 0)) (solution s G A t j b (e 0))| ≤
      (4*Real.exp (speed K (budget C d p)*t))^2*convolution C d p*kernel p i j := by
  rw [sq]
  exact Spin.spatial_covariance g hp h0 i j
    (fun k => h.excitation hpol hg g hp hk hG ht i k a)
    (fun k => h.excitation hpol hg g hp hk hG ht j k b) (by positivity) (by positivity)

end Spin
end Squeezing.WaveQuantum
