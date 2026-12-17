import Kpz.ModeExclusion.FejerLimit

/-!
# Sine and cosine modulations of the spin test

Adding the two real tests cancels the arbitrary phase at the
origin. The resulting weight is the average of the two Fejér
sums centered at opposite momenta.
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology Kpz.Transport
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate.Clock
open scoped ENNReal

namespace Kpz.Profile.Gauge.Rectangular

variable {P R L h x y : ℝ} {j : ℕ}

def modulation (j : ℕ) (a b s : ℝ) :=
  ∑ i : Fin j, ∑ l : Fin j, cos (((l:ℝ)-i)*a) * cos (((l:ℝ)-i)*b+s)

lemma modulation_even (j : ℕ) (a b s : ℝ) :
    modulation j a b s = modulation j a b (-s) := by
  unfold modulation
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  rw [← cos_neg (((i:ℝ)-l)*a),← cos_neg (((i:ℝ)-l)*b+s)]
  ring_nf

lemma modulation_formula (j : ℕ) (a b s : ℝ) :
    modulation j a b s = ((fejer j (b+a) + fejer j (b-a))/2) * cos s := by
  apply mul_left_cancel₀ (two_ne_zero (α:=ℝ))
  rw [two_mul,modulation_even j a b s]
  conv_lhs => rhs; rw [modulation_even,neg_neg]
  simp only [modulation,fejer,← sum_add_distrib,Finset.sum_div,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  rw [mul_add,mul_sub,cos_add,cos_add,cos_add,cos_sub,cos_neg,sin_neg]
  ring

def trig (F : ℝ → ℝ) (P R : ℝ) (j : ℕ) (i : Fin j) := F (i*(R^2/j)*P)

def waveSum (R h p : ℝ) (u : Fin j → ℝ) :=
  ∑ i, ∑ l, u i/R*(u l/R) * cos ((((l:ℝ)-i)*(R^2/j)+4*h)*p)

def pairWeight (j : ℕ) (P R p : ℝ) :=
  (fejer j (R^2/j*(p+P)) + fejer j (R^2/j*(p-P))) / 2 / R^2

lemma waveSum_formula (j : ℕ) (P R h p : ℝ) :
    waveSum R h p (trig cos P R j) + waveSum R h p (trig sin P R j) =
      pairWeight j P R p * cos (4*h*p) := by
  trans modulation j (R^2/j*P) (R^2/j*p) (4*h*p) / R^2
  · simp only [waveSum,trig,modulation,← sum_add_distrib,Finset.sum_div]
    refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
    rw [show ((l:ℝ)-i)*(R^2/j*P) = l*(R^2/j)*P-i*(R^2/j)*P by ring,cos_sub,
      show (((l:ℝ)-i)*(R^2/j)+4*h)*p = (l-i)*(R^2/j*p)+4*h*p by ring]
    ring
  · rw [modulation_formula,pairWeight,mul_add,mul_sub]
    ring

end Kpz.Profile.Gauge.Rectangular
