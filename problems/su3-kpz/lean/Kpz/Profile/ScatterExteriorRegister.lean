import Kpz.Profile.ScatterScaledExchange

/-!
# A register of independent rectangular representations

Each label may have a different height, width and rapidity. The
auxiliary space for a label is the cyclic component of a tensor power
of exterior columns. On the product of these spaces the local moment
identities and pair exchanges extend with identity operators on every
spectator.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax Kpz.CurrentBound MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} [NeZero d]
  {a : α → ℕ} (ha : ∀ i, a i ≤ d) (s : α → RowLabel) (N : ℝ)

def planeLaws (d : ℕ) [NeZero d] (a : α → ℕ) (i : α) : Measure (Plane (Fin d)) :=
  orbitLaw (firstBlock d (a i))

instance planeLaws_probability (i : α) : IsProbabilityMeasure (planeLaws d a i) :=
  orbitLaw_prob _

lemma planeLaws_invariant (d : ℕ) [NeZero d] (a : α → ℕ) : Invariant (planeLaws d a) :=
  fun _ => orbitLaw_invariant _

abbrev ExteriorSite (i : α) := RectangleBasis (ha i) (width N (s i))

abbrev ExteriorRegister := ∀ i, ExteriorSite ha s N i

def exteriorRow (i : α) : Rectangle (ExteriorSite ha s N i) (Fin d) N (s i) :=
  (exteriorRectangle (ha i) (width N (s i))).scaled (ha i)

def exteriorRows : ∀ i, Rectangle (ExteriorRegister ha s N) (Fin d) N (s i) :=
  register (exteriorRow ha s N)

def exteriorGates (i j : α) : unitaryGroup (ExteriorRegister ha s N) ℂ :=
  if h : i ≠ j then
    pairUnitary (ExteriorSite ha s N) h
      ((exteriorRectangle (ha i) (width N (s i))).scaledGate
        (exteriorRectangle (ha j) (width N (s j))) (ha i) (ha j))
  else 1

def exteriorCharge (q : Matrix (Fin d) (Fin d) ℂ) (L : List α) :
    Matrix (ExteriorRegister ha s N) (ExteriorRegister ha s N) ℂ :=
  (L.map fun i => localFactor (ExteriorSite ha s N) i
    ((exteriorRectangle (ha i) (width N (s i))).action q)).sum

lemma exteriorRows_charge {q : Matrix (Fin d) (Fin d) ℂ} (htr : trace q = 0) (L : List α) :
    quantumCharge (exteriorRows ha s N) q L = (N : ℂ)⁻¹ • exteriorCharge ha s N q L := by
  induction L with
  | nil => simp [quantumCharge, exteriorCharge]
  | cons i L ih =>
    change contract q ((localFactor (ExteriorSite ha s N) i).mapMatrix
      (exteriorRow ha s N i).Z) + quantumCharge (exteriorRows ha s N) q L =
      (N : ℂ)⁻¹ • (_ + exteriorCharge ha s N q L)
    rw [ih, contract_map, exteriorRow, RectangleModule.scaled_charge _ _ htr,
      map_smul, smul_add]

def exteriorResolution :
    Coherent (ExteriorRegister ha s N) (α → Plane (Fin d)) (Measure.pi (planeLaws d a)) :=
  Coherent.tensor fun i => (exteriorRectangle (ha i) (width N (s i))).frame

lemma exteriorRows_moments :
    Moments (exteriorResolution ha s N) (exteriorRows ha s N) :=
  register_moments (exteriorRow ha s N)
    (fun i => (exteriorRectangle (ha i) (width N (s i))).frame)
    (fun i => RectangleModule.scaled_moment_ae _ (ha i))

variable {N}

lemma exteriorGates_exchange (hN : 0 < N) {i j : α} (h : i ≠ j) :
    QuantumExchange (exteriorRows ha s N) i j (exteriorGates ha s N i j).val := by
  rw [exteriorGates, dite_eq_left h]
  exact register_pair (exteriorRow ha s N) h
    (RectangleModule.scaledGate_RLL _ _ (ha i) (ha j) hN)

lemma exteriorGates_block (hN : 0 < N) {L M : List α} (hl : (L ++ M).Nodup) :
    ∀ i ∈ L, ∀ j ∈ M, QuantumExchange (exteriorRows ha s N) i j
      (exteriorGates ha s N i j).val := by
  intro i hi j hj
  apply exteriorGates_exchange ha s hN
  rintro rfl
  exact (List.nodup_append.mp hl).2.2 i hi i hj rfl

end Kpz.Profile.Scatter
