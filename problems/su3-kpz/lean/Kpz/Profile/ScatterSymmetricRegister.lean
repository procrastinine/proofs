import Kpz.Profile.ScatterRapidity
import Kpz.Profile.ScatterEgorov

/-!
# Symmetric powers on the full list

Every auxiliary basis, charge and interchange here is specified by the
row labels and the scale. The exchange operator acts on its two selected
labels and as the identity elsewhere. The charge for a traceless probe
is the sum of the original symmetric-power generators divided by N.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

section Contract

variable {d ι κ : Type} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  (q : Matrix d d ℂ) (X Y : Matrix d d (Matrix ι ι ℂ))

lemma contract_map (f : Matrix ι ι ℂ →ₐ[ℂ] Matrix κ κ ℂ) :
    contract q (f.mapMatrix X) = f (contract q X) := by
  simp only [contract, AlgHom.mapMatrix_apply, Matrix.map_apply, map_sum, map_smul]

lemma contract_one :
    contract q (1 : Matrix d d (Matrix ι ι ℂ)) = trace q • (1 : Matrix ι ι ℂ) := by
  simp [contract, Matrix.one_apply, trace, Finset.sum_smul]

lemma contract_sub :
    contract q (X - Y) = contract q X - contract q Y := by
  simp only [contract, Matrix.sub_apply, smul_sub, Finset.sum_sub_distrib]

lemma contract_smul (c : ℂ) :
    contract q (c • X) = c • contract q X := by
  simp only [contract, Matrix.smul_apply, Finset.smul_sum, smul_comm c]

end Contract

lemma contract_symmetric {d : ℕ} (s : ℕ) (N : ℝ) {q : Matrix (Fin d) (Fin d) ℂ}
    (htr : trace q = 0) :
    contract q (symmetricSpin d s N) = (N : ℂ)⁻¹ • (symRep d s).Q q := by
  rw [symmetricSpin, contract_smul, contract_sub, contract_smul, contract_one, htr,
    zero_smul, smul_zero, sub_zero]
  rfl

variable {α : Type} [Fintype α] [DecidableEq α] (d : ℕ) [NeZero d]
  (s : α → RowLabel) (N : ℝ)

def lineLaws (_ : α) : Measure (Plane (Fin d)) := orbitLaw (firstLine d)

instance lineLaws_probability (i : α) : IsProbabilityMeasure (lineLaws d i) := orbitLaw_prob _

lemma lineLaws_invariant : Invariant (α := α) (lineLaws d) :=
  fun _ => orbitLaw_invariant _

abbrev SymRegister := ∀ i, SymBasis d N (s i)

def symmetricRows : ∀ i, Rectangle (SymRegister d s N) (Fin d) N (s i) :=
  register fun i => symmetricRow d N (s i)

def symmetricGates (i j : α) : unitaryGroup (SymRegister d s N) ℂ :=
  if h : i ≠ j then
    pairUnitary (fun k => SymBasis d N (s k)) h (symInterchange d (s i) (s j) N)
  else 1

def totalGenerator (q : Matrix (Fin d) (Fin d) ℂ) (L : List α) :
    Matrix (SymRegister d s N) (SymRegister d s N) ℂ :=
  (L.map fun i => localFactor (fun k => SymBasis d N (s k)) i
    ((symRep d (width N (s i))).Q q)).sum

lemma symmetricRows_charge {q : Matrix (Fin d) (Fin d) ℂ} (htr : trace q = 0) (L : List α) :
    quantumCharge (symmetricRows d s N) q L = (N : ℂ)⁻¹ • totalGenerator d s N q L := by
  induction L with
  | nil => simp [quantumCharge, totalGenerator]
  | cons i L ih =>
    change contract q ((localFactor (fun k => SymBasis d N (s k)) i).mapMatrix
      (symmetricSpin d (width N (s i)) N)) + quantumCharge (symmetricRows d s N) q L =
      (N : ℂ)⁻¹ • (_ + totalGenerator d s N q L)
    rw [ih, contract_map, contract_symmetric _ _ htr, map_smul, smul_add]

variable {d N s}

def symmetricResolution (hd : 2 ≤ d) (s : α → RowLabel) (N : ℝ) :
    Coherent (SymRegister d s N) (α → Plane (Fin d)) (Measure.pi (lineLaws d)) :=
  Coherent.tensor fun i => symmetricFrame (width N (s i)) hd

lemma symmetricRows_moments (hd : 2 ≤ d) :
    Moments (symmetricResolution hd s N) (symmetricRows d s N) :=
  register_moments (fun i => symmetricRow d N (s i)) (fun _ => symmetricFrame _ hd)
    (fun _ => symmetricRow_moment_ae hd _ _)

lemma symmetricGates_exchange (d : ℕ) [NeZero d] (s : α → RowLabel)
    (hN : 0 < N) {i j : α} (h : i ≠ j) :
    QuantumExchange (symmetricRows d s N) i j (symmetricGates d s N i j).val := by
  rw [symmetricGates, dite_eq_left h]
  exact register_pair (fun i => symmetricRow d N (s i)) h (symmetric_RLL d (s i) (s j) hN)

end Kpz.Profile.Scatter
