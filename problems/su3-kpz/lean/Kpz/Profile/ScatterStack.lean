import Kpz.Profile.ScatterPhysical
import Kpz.Profile.ScatterBlockUnitary

/-!
# Exact interchange at a finite physical interval

Regroup each pair of rows by site, using commutation on distinct
registers at distinct sites. The one-site exchange then passes through
the full interval and through the ordered product of any two disjoint
lists. The intertwiner is the block unitary appearing in the finite
trace comparison.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows

namespace Kpz.Profile.Scatter

variable {α : Type} [Fintype α] [DecidableEq α] {n d : ℕ} [NeZero d]
  (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S)
  {a : α → ℕ} (ha : ∀ i, a i ≤ d) (ha₁ : ∀ i, 1 ≤ a i)
  (s : α → RowLabel) (N : ℝ) (r : ℕ)

lemma rowUnitary_spectator {i j : α} (hij : i ≠ j)
    (A : Matrix (ExteriorSite ha s N j) (ExteriorSite ha s N j) ℂ) :
    Commute (rowUnitary S hS ha ha₁ s N r i)
      (auxHom (ExteriorRegister ha s N) (Cfg d r) (localFactor (ExteriorSite ha s N) j A)) := by
  rw [rowUnitary_product]
  exact (commute_word (fun p _ => (physicalGate_local S hS ha ha₁ s N p hij A).symm)).symm

lemma listUnitary_spectator {L M : List α} (h : L.Disjoint M)
    (q : Matrix (Fin d) (Fin d) ℂ) :
    Commute (listUnitary S hS ha ha₁ s N r L)
      (auxHom (ExteriorRegister ha s N) (Cfg d r) (exteriorCharge ha s N q M)) := by
  rw [exteriorCharge, map_list_sum]
  refine Commute.list_sum_right _ _ fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
  refine Commute.list_prod_left _ _ fun W hW => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hW
  have hij : i ≠ j := by
    rintro rfl
    exact h hi hj
  exact rowUnitary_spectator S hS ha ha₁ s N r hij
    ((exteriorRectangle (ha j) (width N (s j))).action q)

lemma rowUnitary_system (hN : 0 < N) :
    ExchangeSystem (rowUnitary S hS ha ha₁ s N r)
      (fun i j => auxHom (ExteriorRegister ha s N) (Cfg d r) (exteriorGates ha s N i j).val) where
  swap i j hij := by
    let G := physicalGate S hS ha ha₁ s N
    let X (i : α) (p : Fin r) := thA p (G i)
    have c (i j : α) (hij : i ≠ j) (p q : Fin r) (hpq : p ≠ q) :
        Commute (X i p) (X j q) := physicalGate_sites S hS ha ha₁ s N hpq hij
    rw [rowUnitary_product, rowUnitary_product]
    rw [zip_words (X i) (X j) (c _ _ hij) (lI_nodup r),
      zip_words (X j) (X i) (c _ _ hij.symm) (lI_nodup r)]
    refine intertwine_word (fun p => ?_) (lI r)
    have e := congrArg (thA p) (physicalGate_exchange S hS ha ha₁ s hN hij)
    simp only [map_mul, thA_aux] at e
    exact e
  spectator i j k hij hki hkj := by
    rw [rowUnitary_product]
    refine commute_word fun p _ => ?_
    have h := physicalGate_spectator S hS ha ha₁ s hN hij hki hkj
    have e := h.map (thA p)
    rwa [thA_aux] at e

theorem listUnitary_exchange (hN : 0 < N) {L M : List α} (hl : (L ++ M).Nodup) :
    auxHom (ExteriorRegister ha s N) (Cfg d r) (blockUnitary (exteriorGates ha s N) L M) *
      (listUnitary S hS ha ha₁ s N r L * listUnitary S hS ha ha₁ s N r M) =
    (listUnitary S hS ha ha₁ s N r M * listUnitary S hS ha ha₁ s N r L) *
      auxHom (ExteriorRegister ha s N) (Cfg d r) (blockUnitary (exteriorGates ha s N) L M) :=
  blockUnitary_exchange (exteriorGates ha s N) (auxHom _ _) hl
    (rowUnitary_system S hS ha ha₁ s N r hN)

end Kpz.Profile.Scatter
