module

public import Squeezing.WaveQuantumSpinProbes

@[expose] public section

/-!
# Collective spin error from the auxiliary evolution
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

variable [DecidableEq ι] {x y : ℝ → E} {q r : ℝ → ι → ι → E}
variable {U : E ≃ₗᵢ[ℂ] E} {m η : ℝ}

def transverse (s : ℝ) (G : Bonds ι) (A : Spins ι (E →L[ℂ] E)) (t : ℝ)
    (e : HilbertBasis (Config ι) ℂ E) (a : ι → Axis) (i : ι) :=
  solution s G A t i (a i) (e 0)

variable {M : ℝ} {a : ι → Axis}

omit [DecidableEq ι] in
theorem Physical.profile (h : Physical s A) (hpol : Polarized A e) (hg : Symmetric G)
    (g : Growth ι C d) (hp : d < p) (hk : 0 ≤ K) (hG : Majorized G (kernel p) K)
    (ht : 0 ≤ t) (hM : 4*Real.exp (speed K (budget C d p)*t) ≤ M)
    (hz : ∀ i, coeff e (transverse s G A t e a i) 0 = 0) :
    ExcitationProfile e p M (transverse s G A t e a) := by
  refine ⟨hz,fun i j => ?_⟩
  have he := h.excitation hpol hg g hp hk hG ht i j (a i)
  have hle := mul_le_mul_of_nonneg_right hM (kernel_nonneg p i j)
  exact ⟨he.positive.trans hle,fun S => (he.bound S).trans (pow_le_pow_left₀ he.positive hle 2)⟩

/-- A comparison on two kinds of input vectors suffices, the vacuum
and the normalized linear responses at each site. The bound is uniform
in the number of sites at fixed growth constants and `len w ≤ 1`. -/
theorem Physical.fluctuation (h : Physical s A) (hpol : Polarized A e) (hg : Symmetric G)
    (g : Growth ι C d) (hp : d < p) (hk : 0 ≤ K) (hG : Majorized G (kernel p) K)
    (ht : 0 ≤ t) (hθ : d < p*θ) (hl : 0 ≤ θ) (hu : θ ≤ 1)
    (he : 0 ≤ ε) (hη : 0 ≤ η) (hm : 0 ≤ m)
    (hx : Perturbed A G s p t ε x q) (hx0 : x 0 = e 0)
    (hd : ∀ u ∈ Set.Icc 0 t, ∀ i j, OnInputs A {i,j} (x u) (x u) (q u i j) (q u i j))
    {v : ι → ℝ → E} {r' : ι → ℝ → ι → ι → E}
    (hv : ∀ k, Perturbed A G s p t ε (v k) (r' k))
    (hv0 : ∀ k, L k = (m:ℂ) • v k 0) (hU : ∀ k, U (v k 0) = v k t)
    (hd' : ∀ k, ∀ u ∈ Set.Icc 0 t, ∀ i j,
      OnInputs A {i,j} (x u) (v k u) (q u i j) (r' k u i j))
    (hz : ∀ i, coeff e (transverse s G A t e a i) 0 = 0)
    (hM : 4*Real.exp (speed K (budget C d p)*t) ≤ M)
    (hy : ExcitationProfile e p M Y) (hL : ExcitationProfile e p M L)
    (hclose : ∀ i, ‖A i (a i) (x t)-U (Y i)‖ ≤ η)
    {b : ι → ι → ℝ} (hb : Schur b B)
    (hY : ∀ i j, Excitation j (coeff e (Y i-L i)) (b i j)) (w : ι → ℝ) :
    ‖collectiveVector (fun i => transverse s G A t e a i-L i) w‖^2 ≤
      (B^2+(3*((2+m)*(responseCost C d p K t ε+(1+η)*η)))^(1-θ)*
        (6*M^2*convolution C d p)^θ*volume C d (p*θ))*len w^2 := by
  let δ := responseCost C d p K t ε+(1+η)*η
  have hδ : 0 ≤ δ := by unfold δ responseCost; positivity
  have h₁ (i j : ι) : |covarianceForm (transverse s G A t e a i)
      (transverse s G A t e a j)-covarianceForm (Y i) (Y j)| ≤ (2+m)*δ := by
    have hh := h.field_transfer hg g hp hk hG ht he hx hd i j (a i) (a j) (hclose i) (hclose j)
    rw [hx0] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hm) hδ)
  have h₂ (i j : ι) : |covarianceForm (transverse s G A t e a i) (L j)-
      covarianceForm (Y i) (L j)| ≤ (2+m)*δ := by
    have hh := h.mixed_transfer hg g hp hk hG ht he hx (hv j) (hd' j) i (a i)
      (hclose i) (hU j) hm (hv0 j)
    rw [hx0] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hδ)
  have hx' := h.profile hpol hg g hp hk hG ht hM hz
  have hM' : 0 ≤ M := le_trans (by positivity) hM
  have hh := approximation g hp hθ hl hu (by positivity : 0 ≤ (2+m)*δ)
    hM' hx' hy hL h₁ h₂ hb hY w
  rw [add_mul _ _ (len w^2),←mul_pow]
  exact hh

end Spin
end Squeezing.WaveQuantum
