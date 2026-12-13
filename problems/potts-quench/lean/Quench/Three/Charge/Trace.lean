module

public import Quench.Three.Charge.Mark

/-!
# Exterior spectral projection for the spin trace

In the cyclic eigenbasis the projector removes precisely those
exterior lines with trivial colour charge. Both spin insertions
and the spatial phases are unchanged.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Matrix Real Filter Topology SpinTorus Spectral RowSpectrum Quench.Potts.Three.Modular
open Quench.Potts.Three.Magnetic.Dilation (bottom sector)
open Contact (Ratio)

local notation "γ₀" => (26/25:ℝ)
local notation "D₀" => (2*π/15:ℝ)

variable {n m : ℕ} {f : Colour → ℝ}

local notation "X" => (Fin n → Colour)
local notation "U" => SpinTorus.transfer Colour n (SpinTorus.scale normalization) (bond ell)

variable [NeZero n] (R : CycleBasis n)

theorem charged_expansion (f : Colour → ℝ) (i : Fin m) (p : Fin n) :
    (chargedPoint f i p : ℂ) = ∑ a, ∑ b,
      if (R.level a).Neutral then 0 else
        (R.strength normalization f i.val (m-i.val) a b : ℂ) *
          star (R.ratio a b ^ p.val) := by
  let A := U
  have he (j : X) :
      A.map Complex.ofReal *ᵥ (R.line j).v = (R.base normalization j : ℂ) • (R.line j).v :=
    transfer_bare calibrated _
  have ht (B : Matrix X X ℝ) : ((trace B : ℝ):ℂ) = trace (B.map Complex.ofRealHom) := by
    simp [Matrix.trace]
  rw [chargedPoint,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,
    Matrix.trace_mul_comm,ht,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,
    Matrix.map_pow,Matrix.map_pow,R.unit.trace_eq]
  refine sum_congr rfl fun a _ => ?_
  erw [← Matrix.mulVec_mulVec,projector_action R a,Matrix.mulVec_smul,dotProduct_smul]
  by_cases ha : (R.level a).Neutral
  · simp [ha]
  simp only [ite_eq_right ha,one_smul,← Matrix.mul_assoc]
  erw [← Matrix.mulVec_mulVec,power_eigen (he a),Matrix.mulVec_smul,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    ← R.unit.resolve ((Matrix.diagonal (fun x : X => f (x p))).map Complex.ofReal *ᵥ (R.line a).v),
    Matrix.mulVec_sum, Matrix.mulVec_sum, dotProduct_smul, dotProduct_sum,
    smul_eq_mul, Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  erw [Matrix.mulVec_smul,power_eigen (he b),Matrix.mulVec_smul,
    Matrix.mulVec_smul,dotProduct_smul,dotProduct_smul]
  have h₁ := R.spin_site f a b p
  rw [strength,← Complex.normSq_eq_norm_sq,Complex.ofReal_mul,← Complex.mul_conj]
  have h₂ := R.entry_swap (fun x => f (x p)) a b
  rw [h₁,star_mul] at h₂
  unfold RowSpectrum.entry at h₂
  erw [h₂]
  simp only [RowSpectrum.spin,RowSpectrum.entry,Complex.star_def,smul_eq_mul,
    Complex.ofReal_pow,Complex.ofReal_mul]
  ring_nf
  rfl

def chargedSignal (f : Colour → ℝ) (A : ℝ) (s t k : ℕ) (q : PairIndex n) :=
  if (R.level q.1).Neutral then 0 else signal R.toRowSpectrum f A s t k q

theorem charged_sum (f : Colour → ℝ) (A : ℝ) (i : Fin m) (p : Fin n) :
    ∑ q, chargedSignal R f A (m-i.val) i.val p.val q = (chargedPoint f i p:ℂ) / (A:ℂ) := by
  rw [charged_expansion R,Fintype.sum_prod_type,Finset.sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div]
  refine sum_congr rfl fun b _ => ?_
  simp only [chargedSignal,signal,charge,Complex.ofReal_div,ite_div,zero_div,div_mul_eq_mul_div]

theorem charged_norm (f : Colour → ℝ) {A : ℝ} (hA : 0 < A) (s t k : ℕ) (q : PairIndex n) :
    ‖chargedSignal R f A s t k q‖ ≤ charge R.toRowSpectrum f A s t q := by
  rw [chargedSignal]
  split
  · rw [norm_zero]; exact charge_nonneg _ _ hA _ _ _
  exact (signal_norm _ _ hA _ _ _ _).le

end Quench.Potts.Three.Magnetic
