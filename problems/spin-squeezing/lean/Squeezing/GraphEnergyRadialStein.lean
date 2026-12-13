module

public import Squeezing.GraphEnergyRadialFunctions

@[expose] public section

/-!
# A finite fluctuation equation for the Gibbs energy and axial charge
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

def steinCost (u v c : ℝ) :=
  v*allowance u v c + 2*kernelCost u v c + 2*kernelCost u v c / u +
    3*thirdCost u / (2*u^2)

private theorem scaled_response {A E B : ℝ} (hn : 0 < N) (hu : 0 < u)
    (he : |E - 2*u*N*B| ≤ A) :
    |step N/u * E - 2*N*step N*B| ≤ A/u := by
  have hs := step_pos hn
  have ha := (abs_nonneg _).trans he
  rw [show step N/u * E - 2*N*step N*B = step N/u * (E-2*u*N*B) by field_simp,
    abs_mul,abs_of_pos (div_pos hs hu)]
  exact (mul_le_mul (div_le_div_of_nonneg_right (step_le hn) hu.le) he
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

private theorem combine {A B E G H J T U V R : ℝ} (hr : 1 ≤ R) (hl : 0 ≤ L)
    (he : T = U + 1/2*V) (ha : |G-T| ≤ v*(A*R)*L)
    (hb : |U-H| ≤ 2*(J*R*L)) (hf : |V-E| ≤ 3*L*thirdCost u / u^2)
    (hd : |E-2*B| ≤ 4*(J*R*L)/u) :
    |G-H-B| ≤ (v*A+2*J+2*J/u+3*thirdCost u/(2*u^2))*R*L := by
  have hh : 0 ≤ 3*L*thirdCost u / u^2 := by unfold thirdCost; positivity
  have h₁ := hf.trans (le_mul_of_one_le_right hh hr)
  rw [abs_le] at ha hb h₁ hd ⊢
  simp only [div_eq_mul_inv,mul_inv_rev] at h₁ hd ⊢
  constructor <;> linarith only [he,ha.1,ha.2,hb.1,hb.2,h₁.1,h₁.2,hd.1,hd.2]

def discrepancy (N : ℕ) (u m : ℝ) (g q : ι → ℝ) (f d : ℝ → ℝ → ℝ) :=
  ∑ i, law g (-1) i * ((u * intensive N u g i - radialH u (intensive N u g i)) *
    sample N u m g q f i - step N * radialB u (intensive N u g i) * sample N u m g q d i)

theorem discrepancy_eq (hn : 0 < N) (hu : 0 < u) (m : ℝ) (g q : ι → ℝ) (f d : ℝ → ℝ → ℝ) :
    N * discrepancy N u m g q f d =
      (∑ i, law g (-1) i * g i * sample N u m g q f i) -
      N * (∑ i, law g (-1) i * radialH u (intensive N u g i) * sample N u m g q f i) -
      N * step N * (∑ i, law g (-1) i * radialB u (intensive N u g i) * sample N u m g q d i) := by
  simp only [discrepancy,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (N:ℝ) * (u * intensive N u g i) = g i := by rw [intensive]; field_simp
  linear_combination law g (-1) i * sample N u m g q f i * he

/-- A finite-volume Stein estimate with the prescribed static error. -/
theorem StaticEstimate.stein [Nonempty ι] {R : ℝ} (e : StaticEstimate P u v c b g R)
    (hq : ∀ i, jz N (b i) = (q i:ℂ) • b i) (hf : Test f d L) :
    |discrepancy N u m g q f d| ≤ steinCost u v c * R * L / N := by
  have hcopy := e
  obtain ⟨h,hn,hu,hv,hj,he,_,_⟩ := hcopy
  have hf' : ∀ i, |sample N u m g q f i| ≤ L := fun _ => hf.val _ _
  have hd' : ∀ i, |sample N u m g q d i| ≤ L := fun _ => hf.grad _ _
  have ha := e.first_test hf'
  have hb := e.planar_response hf'
  have hd := scaled_response hn hu (e.axial_response hd')
  rw [mul_assoc 2 (N:ℝ),mul_assoc 2] at hd
  have hpair := identity h he (sample N u m g q f)
  have ht := tested_flux h hn hu hv hj.le he hq hf m
  have hs := combine (e.one) hf.nonneg hpair ha hb ht hd
  rw [le_div_iff₀ (show (0:ℝ)<N by positivity),mul_comm _ (N:ℝ),
    ←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N),←abs_mul,discrepancy_eq hn hu]
  exact hs

theorem stein [Nonempty ι] (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 ≤ v) (hj : v < u) (hm : Phase u m)
    (he : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i)
    (hq : ∀ i, jz N (b i) = (q i:ℂ) • b i) (hf : Test f d L) :
    |discrepancy N u m g q f d| ≤ steinCost u v c * rate P * L / N :=
  (static_estimate h hg hn hc hu hv hj hm he).stein hq hf


end Squeezing.GraphEnergy.Radial
