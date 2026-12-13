module

public import Quench.Kubo.Channels

/-!
# Energy-resolved response of the local spin

In the joint eigenbasis the cosine field contributes a nonnegative
weight to each ordered transition. After imaginary-time propagation,
the real part of the oscillatory phase gives the observed signal.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n : ℕ} {p β t τ : ℝ} {f : C → ℝ}

local notation "X" => (Fin n → C)

open Real

variable (S : RowSpectrum C n) [NeZero n]

/-- Signed energy difference in lattice units. -/
def shift (i j : X) := (S.line i).energy - (S.line j).energy

def prefactor (β p : ℝ) (f : C → ℝ) (i j : X) :=
  exp (β * theta (S.line i)) * (channel S p i j * ‖S.spin f i j‖^2) /
    trace (heatMatrix C n β)

theorem prefactor_nonneg (β p : ℝ) (f : C → ℝ) (i j : X) :
    0 ≤ prefactor S β p f i j := by
  have h := channel_nonneg S p i j
  have ht := partition_pos C n β
  unfold prefactor
  positivity

theorem phase_re (x y t : ℝ) :
    (Complex.exp (-Complex.I * ↑(-t) * x) * Complex.exp (-Complex.I * t * y)).re =
      cos ((x-y)*t) := by
  rw [← Complex.exp_add,
    show -Complex.I * ↑(-t) * x + -Complex.I * t * y = ↑((x-y)*t : ℝ) * Complex.I by
      push_cast;ring,Complex.exp_ofReal_mul_I_re]

def term (β t s : ℝ) (f : C → ℝ) (p : ℝ) (i j : X) :=
  Complex.exp (-Complex.I * ↑(-t) * (S.line i).energy) *
  Complex.exp (-Complex.I * t * (S.line j).energy) *
  ↑(exp (β*(1-s)*theta (S.line i)) * exp (β*s*theta (S.line j)) : ℝ) *
  (S.spin f i j * S.entry (field p f) j i)

theorem term_re (hp : ∃ l : ℤ, p*n = 2*π*l) (β t s : ℝ) (f : C → ℝ) (i j : X) :
    (term S β t s f p i j).re / trace (heatMatrix C n β) =
      prefactor S β p f i j * cos (shift S i j * t) * exp ((β * shift S i j)*s) := by
  have h : exp (β*(1-s)*theta (S.line i)) * exp (β*s*theta (S.line j)) =
      exp (β * theta (S.line i)) * exp ((β * shift S i j)*s) := by
    rw [← exp_add,← exp_add]
    unfold theta shift
    congr 1
    ring
  rw [term,matrix_element S hp,h,Complex.mul_re,Complex.mul_re,phase_re,
    Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_im,Complex.ofReal_im]
  unfold prefactor shift
  ring

variable {S}

theorem pair_sum (h : S.Orthonormal) (β p t s : ℝ) (f : C → ℝ) :
    observe f t (heatMatrix C n (β*s) * source p f n * heatMatrix C n (β*(1-s))) =
      (∑ i, ∑ j, term S β t s f p i j).re := by
  rw [observe_apply]
  congr 1
  have ht (A B : Matrix X X ℝ) :
      (A*B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
    change (A*B).map Complex.ofRealHom = A.map Complex.ofRealHom * B.map Complex.ofRealHom
    rw [Matrix.map_mul]
  rw [source_diag,Twist.site,ht,ht,h.trace_eq]
  refine sum_congr rfl fun i _ => ?_
  simp only [← Matrix.mulVec_mulVec,unitary_action,heat_action,Matrix.mulVec_smul]
  rw [← h.resolve ((diagonal (field p f)).map Complex.ofReal *ᵥ (S.line i).v)]
  simp only [Matrix.mulVec_sum,Matrix.mulVec_smul,heat_action,unitary_action,
    dotProduct_smul,dotProduct_sum,smul_eq_mul,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [term,Complex.ofReal_mul,RowSpectrum.spin,RowSpectrum.entry]
  ring

theorem pair_expansion (h : S.Orthonormal) (hp : ∃ l : ℤ, p*n = 2*π*l)
    (β t s : ℝ) (f : C → ℝ) :
    pair β p t f n s = ∑ i, ∑ j,
      prefactor S β p f i j * cos (shift S i j * t) * exp ((β * shift S i j)*s) := by
  rw [pair,pair_sum h]
  simp only [Complex.re_sum,sum_div,term_re S hp]

end Quench.Potts.Kubo
end
