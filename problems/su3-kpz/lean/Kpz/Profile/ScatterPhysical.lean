import Kpz.Profile.ScatterRows
import Kpz.Profile.ScatterSites

/-!
# The physical meaning of the spectral exchange

At spectral argument zero the operator-valued factor is the physical
gate up to a scalar depending only on its row. These scalars cancel
between the two orderings. The same exchange therefore holds for the
unitary gates used in a finite interval.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows

namespace Kpz.Profile.Scatter

variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {n d : ℕ} [NeZero d] (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S)
  {a : α → ℕ} (ha : ∀ i, a i ≤ d) (ha₁ : ∀ i, 1 ≤ a i)
  (s : α → RowLabel) {N : ℝ}

def gateScale (a : ℕ) (N : ℝ) (l : RowLabel) : ℂ :=
  ((Real.sqrt ((N * l.v) ^ 2 + RectangleModule.halfWidth a (width N l) ^ 2))⁻¹ : ℂ) * N

lemma RectangleModule.realGate_scaled {b : ℕ} {l : RowLabel} (R : RectangleModule ι d b (width N l))
    (hb : b ≤ d) (hb₁ : 1 ≤ b) (hN : 0 < N) :
    (R.realGate S hS hb hb₁ (N * l.v)).R =
      gateScale b N l • flatten ((R.scaled hb).factor 0) := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [R.realGate_R, R.rof, R.scaled_factor hb hN, mul_zero, map_smul, smul_smul, gateScale,
    mul_assoc, mul_inv_cancel₀ hn, mul_one]

lemma physicalGate_factor (hN : 0 < N) (i : α) :
    physicalGate S hS ha ha₁ s N i =
      gateScale (a i) N (s i) • flatten ((exteriorRows ha s N i).factor 0) := by
  rw [physicalGate, localGate, RectangleModule.realGate_scaled _ _ _ _ _ hN, map_smul,
    Cut.extend_flatten, exteriorRows, register, Rectangle.extend_factor]
  rfl

lemma physicalGate_exchange (hN : 0 < N) {i j : α} (hij : i ≠ j) :
    let U := auxHom (ExteriorRegister ha s N) (Fin d) (exteriorGates ha s N i j).val
    let W := physicalGate S hS ha ha₁ s N
    U * (W i * W j) = (W j * W i) * U := by
  have h := (exteriorGates_exchange ha s hN hij).exchange.zero.flatten_eq
  rw [map_mul, map_mul] at h
  dsimp only
  rw [physicalGate_factor S hS ha ha₁ s hN, physicalGate_factor S hS ha ha₁ s hN,
    smul_mul_smul_comm, smul_mul_smul_comm, Matrix.mul_smul, Matrix.smul_mul, h, mul_comm]

lemma physicalGate_spectator (hN : 0 < N) {i j k : α}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    Commute (auxHom (ExteriorRegister ha s N) (Fin d) (exteriorGates ha s N i j).val)
      (physicalGate S hS ha ha₁ s N k) := by
  have h := (exteriorGates_exchange ha s hN hij).spectator k hki hkj
  have g : Intertwines (exteriorGates ha s N i j).val
      ((exteriorRows ha s N k).factor 0) ((exteriorRows ha s N k).factor 0) :=
    ((Intertwines.one _).smul _).add (h.smul _)
  rw [physicalGate_factor S hS ha ha₁ s hN, commute_iff_eq, Matrix.mul_smul, Matrix.smul_mul,
    g.flatten_eq]

variable (N)

lemma thA_local_sites (I : α → Type)
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    {r : ℕ} {p q : Fin r} (hpq : p ≠ q) {i j : α} (hij : i ≠ j)
    (X : Matrix (I i × Fin d) (I i × Fin d) ℂ)
    (Y : Matrix (I j × Fin d) (I j × Fin d) ℂ) :
    Commute (thA p (Cut.extend (Fin d) (localFactor I i) X))
      (thA q (Cut.extend (Fin d) (localFactor I j) Y)) := by
  let A := (localFactor I i).mapMatrix (flatten.symm X)
  let B := (localFactor I j).mapMatrix (flatten.symm Y)
  exact thA_commuting (A := A) (B := B) (fun k l m n => local_commute I hij
    (flatten.symm X k l) (flatten.symm Y m n)) hpq

lemma thA_local_single (I : α → Type)
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    {r : ℕ} (p : Fin r) {i j : α} (hij : i ≠ j)
    (X : Matrix (I i × Fin d) (I i × Fin d) ℂ) (Y : Matrix (I j) (I j) ℂ) :
    Commute (thA p (Cut.extend (Fin d) (localFactor I i) X))
      (auxHom (∀ i, I i) (Cfg d r) (localFactor I j Y)) := by
  let A := (localFactor I i).mapMatrix (flatten.symm X)
  exact thA_commuting_aux (A := A) (B := localFactor I j Y)
    (fun k l => local_commute I hij (flatten.symm X k l) Y) p

lemma physicalGate_sites {r : ℕ} {p q : Fin r} (hpq : p ≠ q) {i j : α} (hij : i ≠ j) :
    Commute (thA p (physicalGate S hS ha ha₁ s N i))
      (thA q (physicalGate S hS ha ha₁ s N j)) :=
  thA_local_sites (ExteriorSite ha s N) hpq hij
    (localGate S hS ha ha₁ s N i).R (localGate S hS ha ha₁ s N j).R

lemma physicalGate_local {r : ℕ} (p : Fin r) {i j : α} (hij : i ≠ j)
    (A : Matrix (ExteriorSite ha s N j) (ExteriorSite ha s N j) ℂ) :
    Commute (thA p (physicalGate S hS ha ha₁ s N i))
      (auxHom (ExteriorRegister ha s N) (Cfg d r) (localFactor (ExteriorSite ha s N) j A)) :=
  thA_local_single (ExteriorSite ha s N) p hij (localGate S hS ha ha₁ s N i).R A

end Kpz.Profile.Scatter
