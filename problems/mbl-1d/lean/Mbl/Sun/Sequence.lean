module

public import Mbl.Sun.Threshold
public import Mathlib.Probability.Independence.InfinitePi

/-!
# One probability space for all volumes

The fields have arbitrary independent laws. Finite histories are built
by adjoining one field at a time. Restricting one infinite sample gives
the required product law at every stage.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Sequence

open MeasureTheory ProbabilityTheory

/-- Field histories through step n, including the field at step zero. -/
def Sample (n : ℕ) : Type := Nat.rec (motive := fun _ => Type) ℝ (fun _ X => X × ℝ) n

instance sampleSpace (n : ℕ) : MeasurableSpace (Sample n) :=
  Nat.rec (motive := fun n => MeasurableSpace (Sample n))
    (inferInstance : MeasurableSpace ℝ)
    (fun _ m => MeasurableSpace.prod m (inferInstance : MeasurableSpace ℝ)) n

def take (n : ℕ) (ω : ℕ → ℝ) : Sample n :=
  Nat.rec (motive := fun k => Sample k) (ω 0) (fun k x => (x, ω (k+1))) n

theorem take_measurable (n : ℕ) : Measurable (take n) := by
  induction n with
  | zero => exact measurable_pi_apply 0
  | succ n ih => exact ih.prodMk (measurable_pi_apply (n+1))

theorem take_ext (n : ℕ) {x y : ℕ → ℝ} (h : ∀ i ≤ n, x i = y i) : take n x = take n y := by
  induction n with
  | zero => exact h 0 (le_refl _)
  | succ n ih =>
    change (take n x, x (n+1)) = (take n y, y (n+1))
    rw [h (n+1) (le_refl _), ih (fun i hi => h i (Nat.le_succ_of_le hi))]

variable (ν : ℕ → Measure ℝ)

/-- Successive product laws. -/
def law (n : ℕ) : Measure (Sample n) :=
  Nat.rec (motive := fun k => Measure (Sample k)) (ν 0)
    (fun k m => m.prod (ν (k+1))) n

variable [∀ j, IsProbabilityMeasure (ν j)]

instance law_prob (n : ℕ) : IsProbabilityMeasure (law ν n) := by
  induction n with
  | zero => exact (inferInstance : IsProbabilityMeasure (ν 0))
  | succ n ih =>
    change IsProbabilityMeasure ((law ν n).prod (ν (n+1)))
    infer_instance

theorem take_independent (n : ℕ) :
    IndepFun (take n) (fun ω : ℕ → ℝ => ω (n+1)) (Measure.infinitePi ν) := by
  let S := Finset.range (n+1)
  let T : Finset ℕ := {n+1}
  have hd : Disjoint S T := by simp [S, T]
  have hi : iIndepFun (fun i (ω : ℕ → ℝ) => ω i) (Measure.infinitePi ν) :=
    iIndepFun_infinitePi (P := ν) (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)
  let pad (x : S → ℝ) (i : ℕ) := if h : i ∈ S then x ⟨i,h⟩ else 0
  have hm : Measurable pad := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases h : i ∈ S
    · simpa only [pad, dite_eq_left h] using (measurable_pi_apply (X := fun _ : S => ℝ) ⟨i,h⟩)
    · simp only [pad, dite_eq_right h]
      exact measurable_const
  have hs := (hi.indepFun_finset S T hd (fun i => measurable_pi_apply i)).comp
    ((take_measurable n).comp hm)
    (measurable_pi_apply (X := fun _ : T => ℝ) ⟨n+1, by simp [T]⟩)
  have he : (take n ∘ pad) ∘ (fun (ω : ℕ → ℝ) (i : S) => ω i) = take n := by
    funext ω
    apply take_ext
    intro i hi'
    have hc : i ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_le hi')
    simp [pad, hc]
  rw [he] at hs
  exact hs

theorem take_law (n : ℕ) :
    (Measure.infinitePi ν).map (take n) = law ν n := by
  induction n with
  | zero => exact Measure.infinitePi_map_eval ν 0
  | succ n ih =>
    have h := (indepFun_iff_map_prod_eq_prod_map_map
      (take_measurable n).aemeasurable (measurable_pi_apply (n+1)).aemeasurable).mp
      (take_independent ν n)
    rw [ih, Measure.infinitePi_map_eval] at h
    exact h

end Mbl.Sun.Sequence
