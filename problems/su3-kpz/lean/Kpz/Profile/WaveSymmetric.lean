import Kpz.Profile.WaveAbsorption
import Kpz.LaxFamily.Exists

/-!
# Symmetric-power rows at all real rapidities

The symmetric-power sector bound at zero rapidity gives a bound on both
orientations with the explicit rapidity dependence. No hypotheses on
the representation or the transition probabilities remain here.
-/
noncomputable section
open Real Matrix
namespace Kpz.Profile

open Kpz.Rows Kpz.Lax Kpz.LaxFamily
variable {N d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting N d}

lemma perm_gate_eq (hS : IsDefiningSU S) (s : ℕ) (hs : 1 ≤ s) (u : ℝ) :
    laxGate (permData S hS) (perm_R1 hS) s hs u = symGate (d := d) s u := by
  have h : (permData S hS).R s u = Kpz.Rows.R1 (d := d) s u := by
    rw [permData_R,Rof,symZ hS s,Kpz.Rows.R1,Rop,Complex.ofReal_inv]
    rfl
  unfold laxGate symGate
  simp only [h]

theorem symmetric_real_localization (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ), 1 ≤ s → ∀ u : ℝ,
      TwoSidedRow (symGate (d := d) s u) (C * Lsec s * (1+u^2/W0 s)^2) := by
  obtain ⟨_,_,hT⟩ := exists_isSuBasis d
  have hS := fund_isDefiningSU hd (suRep_isDefiningRep hT hd)
  obtain ⟨C,hC,h⟩ := lax_real_localization (perm_R1 hS) (perm_R5 hS)
  refine ⟨C,hC,?_⟩
  intro s hs u
  rw [← perm_gate_eq hS s hs u]
  exact h s hs u

end Kpz.Profile
