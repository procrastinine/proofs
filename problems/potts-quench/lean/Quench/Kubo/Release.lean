module

public import Quench.Kubo.Detection
public import Quench.Kubo.Duhamel

/-!
# Preparing and releasing a cosine spin field

The state is prepared in a static real field and released into the
zero-field Hamiltonian. Linear response of the spin at the origin is
the imaginary-time average with one source insertion.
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

open scoped Matrix.Norms.Operator

/-- A physical cosine field at momentum p. -/
def source (p : ℝ) (f : C → ℝ) (n : ℕ) : Matrix (Fin n → C) (Fin n → C) ℝ :=
  ∑ j : Fin n, Real.cos (p * j.val) • Twist.site j f

/-- The factor exp(−β(H−hD)) with a scalar energy shift shared by
numerator and denominator. -/
def biased (β p : ℝ) (f : C → ℝ) (n : ℕ) (h : ℝ) :=
  NormedSpace.exp (β • ((n * bulkEnergy C) • (1 : Matrix (Fin n → C) (Fin n → C) ℝ) -
    H (finRotate n) + h • source p f n))

def release (β p t : ℝ) (f : C → ℝ) (n : ℕ) (h : ℝ) :=
  if hn : n = 0 then 0 else
    letI : NeZero n := ⟨hn⟩
    observe f t (biased β p f n h) / trace (biased β p f n h)

variable [NeZero n]

theorem release_eq (β p t : ℝ) (f : C → ℝ) (h : ℝ) :
    release β p t f n h = observe f t (biased β p f n h) / trace (biased β p f n h) := by
  rw [release,dite_eq_right (NeZero.ne n)]

def pair (β p t : ℝ) (f : C → ℝ) (n : ℕ) [NeZero n] (s : ℝ) :=
  observe f t (heatMatrix C n (β*s) * source p f n * heatMatrix C n (β*(1-s))) /
    trace (heatMatrix C n β)

theorem release_zero (β p t : ℝ) (hf : ∑ i, f i = 0) :
    release β p t f n 0 = 0 := by
  rw [release_eq,biased,zero_smul,add_zero]
  change observe f t (heatMatrix C n β) / _ = 0
  rw [centred hf,zero_div]

theorem release_deriv (β p t : ℝ) (hf : ∑ i, f i = 0) :
    HasDerivAt (release β p t f n) (β * ∫ s in (0:ℝ)..1, pair β p t f n s) 0 := by
  let X₀ := β • ((n * bulkEnergy C) • (1 : Matrix X X ℝ) - H (finRotate n))
  have h := normalized_deriv X₀ (source p f n) (observe f t)
    (traceLinearMap X ℝ ℝ).toContinuousLinearMap β (centred hf t β)
    (partition_pos C n β).ne'
  have hd (s : ℝ) : NormedSpace.exp (s • X₀) = heatMatrix C n (β*s) := by
    rw [heatMatrix,heat,mul_comm β,← smul_smul]
  have hb (s : ℝ) : NormedSpace.exp (X₀ + s • β • source p f n) = biased β p f n s := by
    rw [biased,smul_add,smul_comm β s]
  change HasDerivAt (fun r : ℝ => observe f t (NormedSpace.exp (X₀ + r • β • source p f n)) /
      trace (NormedSpace.exp (X₀ + r • β • source p f n)))
      (β * ∫ s in (0:ℝ)..1, observe f t (NormedSpace.exp (s • X₀) *
        source p f n * NormedSpace.exp ((1-s) • X₀)) / trace (heatMatrix C n β)) 0 at h
  simp only [hb,hd,← release_eq] at h
  exact h

end Quench.Potts.Kubo
end
