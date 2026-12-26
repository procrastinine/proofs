import Kpz.ThermalRegister.CutLocalRatios
import Kpz.ThermalDefect.Last

/-!
# Cut energies with complex gates

At real rapidities the energy at a cut is the split chain with one site
term and one conjugated bond. The same expression makes sense for any
invertible gate. Its partition ratio is bounded uniformly in the length
of the chain, with no estimate on a complex sweep.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalPressure.Kernel

open Amplification

variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α]
  (η : Bond d) (β : ℝ)

/-- The local change of the energy at a cut for a gate `R`, its inverse `S`
and the outgoing end term `Y`. -/
def defect (R S Y : Term α d) (n : ℕ) : Joint α d (edges n+1) :=
  thA (centreSite n) Y +
    (thA (centreSite n) R * bridgeBond η α n * thA (centreSite n) S - bridgeBond η α n)

/-- The energy at the cut. -/
def energy (R S Y : Term α d) (n : ℕ) : Joint α d (edges n+1) :=
  free η α (edges n) + defect η R S Y n

lemma defect_middle (R S Y : Term α d) (n : ℕ) : Middle n 1 (defect η R S Y n) :=
  (thA_centre_middle _ _).add ((((thA_centre_middle _ _).mul (bridgeBond_middle η n)).mul
    (thA_centre_middle _ _)).sub (bridgeBond_middle η n))

def size (η : Bond d) (R S Y : Term α d) := ‖Y‖ + ‖R‖*‖η.h‖*‖S‖ + ‖η.h‖

lemma defect_norm (R S Y : Term α d) (n : ℕ) : ‖defect η R S Y n‖ ≤ size η R S Y := by
  have hb := bridgeBond_norm (α:=α) η n
  refine (norm_add_le _ _).trans ?_
  rw [size,add_assoc]
  refine add_le_add (term_norm _ _) ((norm_sub_le _ _).trans (add_le_add ?_ hb))
  refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul (term_norm _ _) hb (norm_nonneg _) (norm_nonneg _))) (term_norm _ _)
      (norm_nonneg _) (by positivity))

variable [Nonempty α]

/-- A perturbation near the cut costs a bounded relative weight. -/
lemma relative_bound {X : Joint α d (edges n+1)} {B : ℝ} (hx : Middle n 1 X)
    (hb : ‖X‖ ≤ B) :
    ‖relative (free η α (edges n)) (free η α (edges n) + X) β‖ ≤
      2 * centrePrice η (-β) B 2 := by
  have h₀ : 0 ≤ B := (norm_nonneg _).trans hb
  have hz : Middle n 1 (0 : Joint α d (edges n+1)) := fun b j _ u v => by
    rw [Matrix.zero_mul,Matrix.mul_zero]
  have h := (hz.pair_layers η (-β) hx).bounded (edges n-1)
  have he := relative_eq η β (centreSite n) (0 : Joint α d (edges n+1)) X
  rw [add_zero] at he
  rw [pair_corner,corner_norm,corner_norm,norm_one,one_mul,
    show 1+(edges n-1) = edges n by unfold edges; omega,← he] at h
  have hc : ‖direct (pair η (centreSite n) 0 X (-β) (1+0))‖ ≤ |(-β)| * (2 * ‖η.h‖ + B) := by
    refine direct_norm _ (by positivity) fun b => ?_
    rw [pair,norm_smul,Real.norm_eq_abs,abs_neg]
    exact mul_le_mul_of_nonneg_left (centre_patch_size η (if b then X else 0)
      (B:=B) (by cases b <;> [exact norm_zero.trans_le h₀; exact hb])) (abs_nonneg _)
  refine h.trans ?_
  dsimp only [centrePrice]
  gcongr

/-- An unnormalized expectation at the cut, divided by the free partition
function so that its limit is finite. -/
def raw (E A : Joint α d (edges n+1)) : ℂ :=
  trace (weight E β * A) / partition (free η α (edges n)) β

omit [Nonempty α] in
lemma raw_eq (E A : Joint α d (edges n+1)) :
    raw η β E A = gibbs (free η α (edges n)) β (relative (free η α (edges n)) E β * A) := by
  rw [raw,gibbs,← Matrix.mul_assoc,relative_mul]

lemma raw_bound (R S Y : Term α d) (A : Joint α d (edges n+1)) {B : ℝ}
    (hb : size η R S Y ≤ B) :
    ‖raw η β (energy η R S Y n) A‖ ≤ 2 * centrePrice η (-β) B 2 * ‖A‖ := by
  rw [raw_eq]
  refine (norm_gibbs_le _ _ _ (free_herm η)).trans ((norm_mul_le _ _).trans ?_)
  exact mul_le_mul_of_nonneg_right (relative_bound η β (defect_middle η R S Y n)
    ((defect_norm η R S Y n).trans hb)) (norm_nonneg _)

lemma raw_gibbs {E : Joint α d (edges n+1)} (he : Eᴴ = E) (A : Joint α d (edges n+1)) :
    raw η β E A = gibbs E β A * raw η β E 1 := by
  have hp := partition_ne_zero E β he
  rw [raw,raw,gibbs,Matrix.mul_one,← partition]
  field_simp

/-- For a train with fixed ends the formula gives its energy at the cut. -/
lemma energy_train {R : Gate α d} {T : Train η R} {X : Bool → Term α d}
    (h : ∀ n b, T.C n b = thA (endSite b n) (X b)) (n : ℕ) :
    T.centre n = energy η R.R R.Rᴴ (X true) n := by
  rw [Train.FixedEnds.centre_eq ⟨X,h⟩,Train.nearTerm,h]
  change _ + padHalf false n (thA (endSite true _) (X true)) + _ = _
  rw [padHalf_near,energy,defect,free_split,turnBy,Gate.Rg,thA_conjTranspose]
  abel

end Kpz.ThermalPressure.Kernel
