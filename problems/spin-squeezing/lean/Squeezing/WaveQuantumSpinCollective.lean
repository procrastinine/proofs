module

public import Squeezing.WaveQuantumSpinCovariance

@[expose] public section

/-!
# Interpolation of the collective spin fluctuation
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
variable [PseudoMetricSpace ι] {C d p θ : ℝ} {X Y L : ι → E}

/-- Each field vector's vacuum component vanishes and each excited site has
an amplitude bounded by a kernel centered at the initial site. -/
structure ExcitationProfile (e : HilbertBasis (Config ι) ℂ E) (p K : ℝ) (X : ι → E) : Prop where
  centered : ∀ i, coeff e (X i) 0 = 0
  bound : ∀ i j, Excitation j (coeff e (X i)) (K*kernel p i j)

omit [CompleteSpace E] in
theorem ExcitationProfile.pair (g : Growth ι C d) (hp : d < p) (hk : 0 ≤ K)
    (hx : ExcitationProfile e p K X) (hy : ExcitationProfile e p K Y) (i j : ι) :
    |covarianceForm (X i) (Y j)| ≤ K^2*convolution C d p*kernel p i j := by
  rw [sq]
  exact spatial_covariance g hp (hx.centered i) i j (hx.bound i) (hy.bound j) hk hk

omit [CompleteSpace E] in
theorem collective_transfer (g : Growth ι C d) (ht : d < p*θ) (hl : 0 ≤ θ)
    (hu : θ ≤ 1) (he : 0 ≤ ε) (hk : 0 ≤ K)
    (hlo : ∀ i j, |covarianceForm (X i) (X j)-covarianceForm (Y i) (Y j)| ≤ ε)
    (hhi : ∀ i j, |covarianceForm (X i) (X j)-covarianceForm (Y i) (Y j)| ≤ K*kernel p i j)
    (a : ι → ℝ) :
    |‖collectiveVector X a‖^2-‖collectiveVector Y a‖^2| ≤
      ε^(1-θ)*K^θ*volume C d (p*θ)*len a^2 := by
  have hh := collective (g.interpolate ht hl hu he hk hlo hhi) a a
  simp only [mul_sub,sub_mul,sum_sub_distrib] at hh
  rw [collective_norm,collective_norm]
  exact hh.trans (le_of_eq (by ring))

omit [CompleteSpace E] in
theorem difference_comparison {x x' y y' l l' : E}
    (h : |covarianceForm x x'-covarianceForm y y'| ≤ ε)
    (hm : |covarianceForm x l'-covarianceForm y l'| ≤ ε)
    (hm' : |covarianceForm x' l-covarianceForm y' l| ≤ ε) :
    |covarianceForm (x-l) (x'-l')-covarianceForm (y-l) (y'-l')| ≤ 3*ε := by
  rw [covariance_difference,covariance_difference,covariance_symm l x',covariance_symm l y']
  rw [abs_le] at *
  constructor <;> linarith

omit [CompleteSpace E] in
theorem ExcitationProfile.difference (g : Growth ι C d) (hp : d < p) (hk : 0 ≤ K)
    (hx : ExcitationProfile e p K X) (hy : ExcitationProfile e p K Y) (hl : ExcitationProfile e p K L)
    (i j : ι) :
    |covarianceForm (X i-L i) (X j-L j)-covarianceForm (Y i-L i) (Y j-L j)| ≤
      (6*K^2*convolution C d p)*kernel p i j := by
  have h (u v m : ℝ) (hu : |u| ≤ m) (hv : |v| ≤ m) : |u-v| ≤ 2*m :=
    (abs_sub _ _).trans ((add_le_add hu hv).trans (le_of_eq (two_mul _).symm))
  have he := h _ _ _ (hx.pair g hp hk hx i j) (hy.pair g hp hk hy i j)
  have hm := h _ _ _ (hx.pair g hp hk hl i j) (hy.pair g hp hk hl i j)
  have hm' := h _ _ _ (hx.pair g hp hk hl j i) (hy.pair g hp hk hl j i)
  rw [kernel_symm p j i] at hm'
  exact (difference_comparison he hm hm').trans (le_of_eq (by ring))

omit [CompleteSpace E] in
/-- Two local comparisons suffice. One measures a pair of transverse
fields on the vacuum and the other pairs a single field with the
linear response. Interpolation controls the sum over all sites. -/
theorem approximation (g : Growth ι C d) (hp : d < p) (ht : d < p*θ)
    (hl : 0 ≤ θ) (hu : θ ≤ 1) (he : 0 ≤ ε) (hk : 0 ≤ K)
    (hx : ExcitationProfile e p K X) (hy : ExcitationProfile e p K Y) (hL : ExcitationProfile e p K L)
    (hlo : ∀ i j, |covarianceForm (X i) (X j)-covarianceForm (Y i) (Y j)| ≤ ε)
    (hm : ∀ i j, |covarianceForm (X i) (L j)-covarianceForm (Y i) (L j)| ≤ ε)
    {b : ι → ι → ℝ} (hb : Schur b B)
    (hY : ∀ i j, Excitation j (coeff e (Y i-L i)) (b i j))
    (a : ι → ℝ) :
    ‖collectiveVector (fun i => X i-L i) a‖^2 ≤ (B*len a)^2+
      (3*ε)^(1-θ)*(6*K^2*convolution C d p)^θ*volume C d (p*θ)*len a^2 := by
  have hz (i : ι) : coeff e (Y i-L i) 0 = 0 := by
    rw [coeff,inner_sub_right]
    exact sub_eq_zero.mpr ((hy.centered i).trans (hL.centered i).symm)
  have hc := convolution_nonneg g.constant hp
  have hh := collective_transfer (X:=fun i => X i-L i) (Y:=fun i => Y i-L i)
    g ht hl hu (by positivity : 0 ≤ 3*ε) (by positivity : 0 ≤ 6*K^2*convolution C d p)
    (fun i j => difference_comparison (hlo i j) (hm i j) (hm j i))
    (hx.difference g hp hk hy hL) a
  exact le_add_of_sub_left_le (le_trans (sub_le_sub_left (collective_le hz hb hY a) _)
    ((le_abs_self _).trans hh))

end Spin
end Squeezing.WaveQuantum
