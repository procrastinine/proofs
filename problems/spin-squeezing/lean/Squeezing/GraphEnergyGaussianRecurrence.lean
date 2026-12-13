module

public import Squeezing.GraphEnergyGaussianTaylor

@[expose] public section

/-!
# The finite Ward identity in the joint energy and charge basis

Detailed balance changes a sum over energy gaps into the first backward
difference along the charge lattice. The exact spin commutator supplies
the small correction from exchanging the two orientations.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open RotationSpectrum
variable {N : ℕ} {β m r K a T : ℝ} {w : Magnet N} {b : w.Frame} {f : ℝ → ℝ}

def diff (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) := (f x-f (x-δ))/δ

def score (δ a : ℝ) (f : ℝ → ℝ) (x : ℝ) := diff δ f x-a*x*f x

def flux (b : w.Frame) (a : ℝ) (f : ℝ → ℝ) (i : b.ι) :=
  row b i * score (step N) a f (charge b i) -
    2*step N^2*charge b i*f (charge b i-step N)

theorem score_bound {δ : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (hk : a ≤ K)
    (hf : ∀ x, |f x| ≤ 1+|x|) (hd : ∀ x, |diff δ f x| ≤ T) (x : ℝ) :
    |score δ a f x| ≤ (T+2*K)*(1+x^2) := by
  rw [score]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha]
  have hh := mul_le_mul_of_nonneg_left (hf x) (mul_nonneg ha (abs_nonneg x))
  have hv : |x| *(1+|x|) ≤ 2*(1+x^2) := by
    linarith only [sq_abs x,sq_nonneg (|x|-1),sq_nonneg x]
  have ht := mul_le_mul_of_nonneg_left hv ha
  linarith only [hh,ht,hd x,mul_le_mul_of_nonneg_right hk
    (by positivity : 0 ≤ 1+x^2),mul_nonneg hT (sq_nonneg x)]

theorem remainder_bound {δ ε : ℝ} (hδ : 0 ≤ δ) (h₁ : δ ≤ 1) (he : δ ≤ ε)
    (hf : ∀ x, |f x| ≤ 1+|x|) (x : ℝ) :
    |2*δ^2*x*f (x-δ)| ≤ 4*ε*(1+x^2) := by
  have hh : |f (x-δ)| ≤ 2+|x| := by
    have hx := abs_sub x δ
    rw [abs_of_nonneg hδ] at hx
    linarith only [hx,h₁,hf (x-δ)]
  have hv : |x| * |f (x-δ)| ≤ 2*(1+x^2) := by
    linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg x),sq_abs x,
      sq_nonneg (|x|-1)]
  have hd : δ^2 ≤ ε := by linarith only [he,mul_le_mul_of_nonneg_left h₁ hδ]
  rw [mul_assoc _ x,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*δ^2),abs_mul]
  linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg δ),
    mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 1+x^2)]

namespace Criteria
variable (h : Criteria b β a m r K)

theorem recurrence (h : Criteria b β a m r K) (hβ : 0 < β) (f : ℝ → ℝ) :
    ∑ i, ∑ j, discrepancy b β a f i j =
      ∑ i, b.prob β i * flux b a f i := by
  have hd := step_pos h.size
  have ht : ∑ i, ∑ j, (b.prob β i-b.prob β j)*b.strength i j*f (charge b i) =
      ∑ i, b.prob β i * (row b i*f (charge b i)-col b i*f (charge b i-step N)) :=
    ((b.data hβ zero_lt_one hd).shift f).symm
  have he (i j : b.ι) : discrepancy b β a f i j =
      (b.prob β i-b.prob β j)*b.strength i j*f (charge b i)/step N -
        b.prob β i*(a*charge b i*f (charge b i))*b.strength i j := by
    unfold discrepancy
    ring
  simp only [he,Finset.sum_sub_distrib,←Finset.sum_div]
  rw [ht,Finset.sum_div,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh : col b i = 2*step N^3*charge b i+row b i := sub_eq_iff_eq_add.mp (h.bracket i)
  rw [←Finset.mul_sum,hh,flux,score,diff]
  unfold row
  field_simp
  ring

theorem local_error (h : Criteria b β a m r K) (hT : 0 ≤ T)
    (hf : ∀ x, |f x| ≤ 1+|x|) (hd : ∀ x, |diff (step N) f x| ≤ T) (i : b.ι) :
    step N*r * |flux b a f i-m^2 * score (step N) a f (charge b i)| ≤
    (T+2*K)*((1+charge b i^2)*(row b i-m^2)^2) +
      (T+2*K+4)*(step N*r)^2 * (1+charge b i^2) := by
  let ε := step N*r
  let x := charge b i
  have hδ := step_pos h.size
  have hε : step N ≤ ε := le_mul_of_one_le_right hδ.le h.large
  have h₀ : 0 ≤ ε := hδ.le.trans hε
  have hk := h.K_pos
  have hh := score_bound hT h.positive h.drift hf hd x
  have hs := remainder_bound hδ.le (step_le h.size) hε hf x
  have hw : ε * |row b i-m^2| ≤ (row b i-m^2)^2 + ε^2 := by
    linarith only [sq_nonneg (|row b i-m^2|-ε),sq_abs (row b i-m^2),
      sq_nonneg (row b i-m^2),sq_nonneg ε]
  rw [flux,sub_right_comm,←sub_mul]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) h₀).trans
  rw [abs_mul,mul_add,←mul_assoc]
  have hy := mul_le_mul hw hh (abs_nonneg _) (by positivity)
  have hu := mul_le_mul_of_nonneg_left hs h₀
  dsimp only [ε,x] at hy hu
  linarith only [hy,hu]
def replacementCost (K T : ℝ) := (T+2*K)*K + (T+2*K+4)

theorem replace_score (h : Criteria b β a m r K) (hT : 0 ≤ T)
    (hf : ∀ x, |f x| ≤ 1+|x|) (hd : ∀ x, |diff (step N) f x| ≤ T) :
    |(∑ i, b.prob β i * flux b a f i) -
        m^2 * (∑ i, b.prob β i * score (step N) a f (charge b i))| ≤
      replacementCost K T * (step N*r) * (1+moment b β 2) := by
  have hδ := step_pos h.size
  have hε := mul_pos hδ h.r_pos
  have hk := h.K_pos
  have hp (i) := (b.prob_pos β i).le
  apply le_of_mul_le_mul_left _ hε
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hε.le).trans
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h.local_error hT hf hd i) (hp i)
  simp only [mul_left_comm (m^2) (b.prob β _),←mul_sub,abs_mul,abs_of_nonneg (hp _),
    Finset.mul_sum,mul_left_comm (step N*r) (b.prob β _)]
  apply hh.trans
  have ht (i : b.ι) :
      b.prob β i * ((T+2*K)*((1+charge b i^2)*(row b i-m^2)^2) +
        (T+2*K+4)*(step N*r)^2 * (1+charge b i^2)) =
      (T+2*K)*(b.prob β i * ((1+charge b i^2)*(row b i-m^2)^2)) +
      (T+2*K+4)*(step N*r)^2 * (b.prob β i + b.prob β i*charge b i^2) := by ring
  simp only [ht,Finset.sum_add_distrib,←Finset.mul_sum,b.prob_sum]
  have hr := mul_le_mul_of_nonneg_left h.mass (by positivity : 0 ≤ T+2*K)
  have hq := moment_nonneg b β
  have hv : 0 ≤ (T+2*K)*K*(step N*r)^2*moment b β 2 := by positivity
  unfold errorMass at hr
  unfold replacementCost
  unfold moment at hv ⊢
  linarith only [hr,hv]


end Criteria

end Squeezing.GraphEnergy.Gaussian
