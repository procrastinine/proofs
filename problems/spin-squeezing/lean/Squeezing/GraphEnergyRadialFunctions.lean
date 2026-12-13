module

public import Squeezing.GraphEnergyRadialFlux

@[expose] public section

/-!
# Energy drift and the second coefficient of the fluctuation equation
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open Gaussian (step step_pos step_normal step_le)
open MeanField Sharp
variable {P : Mat N} {u v c m L : ℝ}
  {b : OrthonormalBasis ι ℂ (Space N)} {g q : ι → ℝ} {f d : ℝ → ℝ → ℝ}

def radialH (u x : ℝ) := extend aFun aSlope (4*u^2*x) / 2
def radialB (u x : ℝ) := extend bFun bSlope (4*u^2*x) / (2*u)
def intensive (N : ℕ) (u : ℝ) (g : ι → ℝ) (i : ι) := g i / (u*N)

theorem radial_root (hu : 0 < u) (x : ℝ) :
    Real.sqrt (4*u^2*x) / 2 = u*Real.sqrt x := by
  rw [show 4*u^2*x = (2*u)^2*x by ring,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity : 0 ≤ 2*u)]
  ring

theorem radialH_of_nonneg (hu : 0 < u) {x : ℝ} (hx : 0 ≤ x) :
    radialH u x = u*Real.sqrt x/2 * Real.tanh (u*Real.sqrt x) := by
  rw [radialH,extend_nonneg _ _ (by positivity),radial_root hu x,aFun]
  ring

theorem radialB_of_nonneg (hu : 0 < u) {x : ℝ} (hx : 0 ≤ x) :
    radialB u x = u*x/2 * (1 - Real.tanh (u*Real.sqrt x)^2) := by
  rw [radialB,extend_nonneg _ _ (by positivity),radial_root hu x,bFun,mul_pow,
    Real.sq_sqrt hx,sech2]
  field_simp

omit [Fintype ι] in
theorem target_eq (hn : 0 < N) (hu : 0 < u) (g : ι → ℝ) (i : ι) :
    4*u^2*intensive N u g i = target N u g i := by
  rw [intensive,target]
  field_simp

variable [Nonempty ι]

theorem StaticEstimate.planar_response {R : ℝ} (e : StaticEstimate P u v c b g R) {F : ι → ℝ} (hf : ∀ i, |F i| ≤ L) :
    |(∑ i, ∑ j, transition b g i j * gap g i j * tilt g i j * F i) -
      N * ∑ i, law g (-1) i * radialH u (intensive N u g i) * F i| ≤
        2*(kernelCost u v c * R * L) := by
  have hn := e.size
  have hu := e.positive
  have hh := e.replace_test a_kernel hf
  have hx (i j : ι) : transition b g i j * gap g i j * tilt g i j * F i =
      2*(transition b g i j * aFun (gap g i j/2) * F i) := by rw [tilt,aFun]; ring
  have hy (i : ι) : law g (-1) i * radialH u (intensive N u g i) * F i =
      (1/2)*(law g (-1) i * extend aFun aSlope (target N u g i) * F i) := by
    rw [radialH,target_eq hn hu]
    ring
  simp only [hx,hy,←Finset.mul_sum]
  rw [abs_le] at hh ⊢
  constructor <;> linarith only [hh.1,hh.2]

theorem StaticEstimate.axial_response {R : ℝ} (e : StaticEstimate P u v c b g R) {D : ι → ℝ} (hd : ∀ i, |D i| ≤ L) :
    |evenFlux (transition b g) g D -
      (2*u*N) * ∑ i, law g (-1) i * radialB u (intensive N u g i) * D i| ≤
        4*(kernelCost u v c * R * L) := by
  have hn := e.size
  have hu := e.positive
  have hh := e.replace_test b_kernel hd
  have hx (i j : ι) : transition b g i j * gap g i j ^ 2 * (1-tilt g i j ^ 2) * D i =
      4*(transition b g i j * bFun (gap g i j/2) * D i) := by rw [tilt,bFun,sech2]; ring
  have hy (i : ι) : law g (-1) i * radialB u (intensive N u g i) * D i =
      (2*u)⁻¹*(law g (-1) i * extend bFun bSlope (target N u g i) * D i) := by
    rw [radialB,target_eq hn hu]
    ring
  simp only [evenFlux,hx,hy,←Finset.mul_sum]
  rw [←mul_assoc (2*u*N),show 2*u*N*(2*u)⁻¹ = N by field_simp]
  rw [abs_le] at hh ⊢
  constructor <;> linarith only [hh.1,hh.2]


end Squeezing.GraphEnergy.Radial
