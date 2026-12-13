import Kpz.Profile.ScatterClassicalSample
import Kpz.Profile.LimitRectangles

/-!
# Matching the quantum and classical signed lists

Outside the exceptional set the two activity conditions select the
same marks. The lower bound on rapidity differences gives separation
of the ordered list, so the canonical scattering map agrees with the
map used in the finite trace comparison. Thus the three cut identities
suffice for the rectangular comparison at that sample.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {X Ω : Type*} {d : ℕ} [NeZero d] {N R ε : ℝ} {s : Sample X}
  {v : X → ℝ} {W : Set X}

lemma matched_off_excluded (h : s ∉ excludedMarks v W R) (i : Fin s.1) :
    s.2 i.val ∉ W := fun hi => h (Or.inl ⟨i.val, i.isLt, Or.inl hi⟩)

lemma geometry_off_excluded (l : X → RowLabel) (h : s ∉ excludedMarks (fun x => (l x).v) W R)
    (hR : 1 ≤ R) (hN : R ≤ N) (hw : ∀ x ∉ W, (l x).r ≤ 1 ∧ 1 ≤ R * (l x).r) :
    Geometry (sampleMarks l s) R N where
  one := hR
  scale := hN
  small i := (hw _ (matched_off_excluded h i)).1
  wide i := (hw _ (matched_off_excluded h i)).2
  gap i j hij := by
    have hp : 0 < R := zero_lt_one.trans_le hR
    rw [mul_comm, ← div_le_iff₀ hp]
    by_contra! hc
    exact h (Or.inr ⟨j.val, j.isLt, i.val, i.isLt, fun e => hij (Fin.ext e.symm), hc⟩)

lemma geometry_of_support (l : X → RowLabel) (h : s ∉ excludedMarks (fun x => (l x).v) W R)
    (he : 0 < ε) (hu : ε < 1/4) (hR : 4 / ε ≤ R) (hN : R ≤ N / 2)
    (hw : ∀ x ∉ W, ε / 2 ≤ (l x).r ∧ (l x).r ≤ 3 * ε) :
    Geometry (sampleMarks l s) R N := by
  have h₁ : 4 ≤ R * ε := (div_le_iff₀ he).mp hR
  have h₂ : 1 ≤ R := (show 1 ≤ 4 / ε from (le_div_iff₀ he).mpr (by linarith)).trans hR
  apply geometry_off_excluded l h h₂ (by linarith)
  intro x hx
  obtain ⟨hlo, hhi⟩ := hw _ hx
  refine ⟨by linarith, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hlo (show 0 ≤ R by linarith)]

lemma positiveList_congr {A B : Set X} (S : Set X)
    (hm : ∀ i : Fin s.1, s.2 i.val ∈ A ↔ s.2 i.val ∈ B) :
    positiveList A S s = positiveList B S s := by
  have he : selection A S s = selection B S s := by
    funext i
    simp [selection, hm i]
  rw [positiveList, positiveList, he]

variable [MeasurableSpace X] [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {F : ℝ × Ω → X → ℂ}

theorem rectangleMatch_of_sparse_cut (A B P : Set X) (a : X → ℕ) (l : X → RowLabel)
    (q : Matrix (Fin d) (Fin d) ℂ) (ha : ∀ i, sampleMarks a s i ≤ d)
    (hm : ∀ i : Fin s.1, s.2 i.val ∈ A ↔ s.2 i.val ∈ B)
    (hg : Geometry (sampleMarks l s) R N) (ht : trace q = 0)
    (hcut : let L := positiveList A P s
            let M := negativeList A P s
            let r := sampleMarks l s
            CutIdentities N κ F s (blockUnitary (exteriorGates ha r N) L M)
              ((N:ℂ)⁻¹ • exteriorCharge ha r N q L) ((N:ℂ)⁻¹ • exteriorCharge ha r N q M)) :
    RectangleMatch q N R κ F s (classicalSample B P a l q s) := by
  let r := sampleMarks l s
  let L := positiveList A P s
  let M := negativeList A P s
  have hn : (L ++ M).Nodup := signedLists_nodup A P s
  have hs := hg.separated hn
  refine ⟨Fin s.1, ExteriorRegister ha r N, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, planeLaws d (sampleMarks a s), inferInstance,
    r, exteriorResolution ha r N, exteriorRows ha r N, exteriorGates ha r N, L, M,
    orderPlanes (sampleMarks a s) L M d hs, (Fintype.card_fin _).le, planeLaws_invariant _ _,
    hg, exteriorRows_moments ha r N, hn, orderPlanes_spec _ _ _ hs,
    exteriorGates_block ha r hg.scale_pos hn, ?_, ?_⟩
  · rw [exteriorRows_charge ha r N ht, exteriorRows_charge ha r N ht]
    exact hcut
  rw [classicalSample, ← positiveList_congr P hm, negativeList, ← positiveList_congr Pᶜ hm]
  exact planeCost_eq (sampleMarks a s) q L M hs

end Kpz.Profile.Scatter
