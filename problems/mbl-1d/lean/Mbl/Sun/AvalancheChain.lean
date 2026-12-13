module

public import Mbl.Sun.AvalancheWord

/-!
# An exterior word along one realization of a Quantum Sun

The chain has an arbitrary nonempty finite bath. Volume n includes
spins with indices from 0 through n. A cut k erases the bath and
the first k spins. All cuts and times use the same random sequence
of one-step increases in the prediction error.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Sequence

open Matrix MeasureTheory Mbl.Memory Avalanche
open scoped Matrix.Norms.L2Operator

variable {ι : Type}

/-- A simultaneous readout of the spins with indices at least k.
Coordinates below the cut are replaced by a fixed bit. -/
def exterior (k : ℕ) (n : ℕ) : States ι n → States Unit n :=
  Nat.rec (motive := fun i => States ι i → States Unit i)
    (fun x : ι × Bool => ((), if k = 0 then x.2 else false))
    (fun i p (x : States ι i × Bool) => (p x.1, if k ≤ i+1 then x.2 else false)) n

lemma exterior_empty (k n : ℕ) (h : n < k) :
    ∃ a : States Unit n, exterior (ι := ι) k n = fun _ => a := by
  induction n with
  | zero =>
    refine ⟨((),false), ?_⟩
    funext x
    change ((), if k = 0 then (x : ι × Bool).2 else false) = _
    rw [ite_eq_right (by omega : k ≠ 0)]
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih (by omega)
    refine ⟨(a,false), ?_⟩
    funext x
    change (exterior k n (x : States ι n × Bool).1, if k ≤ n+1 then x.2 else false) = _
    rw [ha, ite_eq_right (not_le.mpr h)]
    rfl

namespace Chain

variable [Fintype ι] [DecidableEq ι] [Nonempty ι] (C : Chain ι)
    {w : ℕ → ℝ}

/-- An increment is computed from the two successive Hamiltonians,
without choosing observables or diagonalizing bases. -/
def wordStep (w : ℕ → ℝ) : (n : ℕ) → Sample n → ℝ
  | 0 => fun x => rise (fun _ => C.H) ((C.run 0).H x) (w 0) (w 0)
  | n+1 => fun x => rise (fun _ => (C.run n).H x.1) ((C.run (n+1)).H x) (w n) (w (n+1))

def wordIncrement (w : ℕ → ℝ) (n : ℕ) (ω : ℕ → ℝ) := C.wordStep w n (take n ω)

def wordChange (k n : ℕ) (ω : ℕ → ℝ) (t : ℝ) : ℝ :=
  changed ((C.run n).H (take n ω)) (exterior k n) t

lemma wordStep_nonneg (w : ℕ → ℝ) (n : ℕ) (x : Sample n) :
    0 ≤ C.wordStep w n x := by
  cases n <;> exact rise_nonneg _ _ _ _

lemma wordStep_le_one (hw : ∀ j, 0 < w j) (n : ℕ) (x : Sample n) :
    C.wordStep w n x ≤ 1 := by
  cases n with
  | zero => exact rise_le_one (fun _ => C.herm) ((C.run 0).herm x) (hw 0) (hw 0)
  | succ n =>
    exact rise_le_one (fun _ => (C.run n).herm x.1)
      ((C.run (n+1)).herm x) (hw n) (hw (n+1))

lemma wordStep_measurable (hw : ∀ j, 0 < w j) (n : ℕ) :
    Measurable (C.wordStep w n) := by
  cases n with
  | zero =>
    exact rise_measurable (A := fun _ _ => C.H) (fun _ => stronglyMeasurable_const)
      (fun _ _ => C.herm) (C.run 0).measurable (C.run 0).herm (hw 0) (hw 0)
  | succ n =>
    exact rise_measurable (A := fun _ (x : Sample n × ℝ) => (C.run n).H x.1)
      (fun _ => (C.run n).measurable.comp_measurable measurable_fst)
      (fun _ x => (C.run n).herm x.1) (C.run (n+1)).measurable (C.run (n+1)).herm
      (hw n) (hw (n+1))

lemma wordIncrement_nonneg (w : ℕ → ℝ) (n : ℕ) (ω : ℕ → ℝ) :
    0 ≤ C.wordIncrement w n ω := C.wordStep_nonneg w n _

lemma wordIncrement_measurable (hw : ∀ j, 0 < w j) (n : ℕ) :
    Measurable (C.wordIncrement w n) :=
  (C.wordStep_measurable hw n).comp (take_measurable n)

/-- At a fixed sample, every Boolean function of the exterior has a
spectral prediction of this quality. The cost starts at the cut. -/
theorem exterior_distance (hw : ∀ j, 0 < w j) (k n : ℕ) (ω : ℕ → ℝ)
    (f : States Unit n → Bool) :
    distance ((C.run n).H (take n ω)) (test (f ∘ exterior k n)) (w n) ≤
      ∑ j ∈ Finset.Ico k (n+1), C.wordIncrement w j ω := by
  induction n with
  | zero =>
    by_cases hk : k = 0
    · subst k
      rw [Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
      refine (distance_step (fun _ => C.H) _ (w 0) _ _).trans ?_
      have hz (s : Bool) :
          distance C.H (test (fun i : ι => f (exterior 0 0 (i,s)))) (w 0) = 0 :=
        distance_constant C.herm (hw 0) (f ((),s))
      let d (s : Bool) := distance C.H (test (fun i : ι => f (exterior 0 0 (i,s)))) (w 0)
      change max (d false) (d true) + C.wordIncrement w 0 ω ≤ C.wordIncrement w 0 ω
      rw [show d false = 0 from hz false, show d true = 0 from hz true, max_self, zero_add]
    obtain ⟨a,ha⟩ := exterior_empty (ι := ι) k 0 (by omega)
    rw [ha, Function.comp_def, distance_constant (C.run 0 |>.herm _) (hw 0),
      Finset.Ico_eq_empty_of_le (by omega : 0+1 ≤ k), Finset.sum_empty]
  | succ n ih =>
    by_cases hk : k ≤ n+1
    · rw [Finset.sum_Ico_succ_top hk]
      refine (distance_step (fun _ => (C.run n).H (take n ω)) _ (w n) _ _).trans
        (add_le_add ?_ le_rfl)
      apply max_le
      · exact ih (fun a => f (a, if k ≤ n+1 then false else false))
      · exact ih (fun a => f (a, if k ≤ n+1 then true else false))
    obtain ⟨a,ha⟩ := exterior_empty (ι := ι) k (n+1) (by omega)
    rw [ha, Function.comp_def, distance_constant (C.run (n+1) |>.herm _) (hw (n+1)),
      Finset.Ico_eq_empty_of_le (by omega : n+1+1 ≤ k), Finset.sum_empty]

theorem wordChange_bound (hw : ∀ j, 0 < w j) (k n : ℕ) (ω : ℕ → ℝ) (t : ℝ) :
    C.wordChange k n ω t ≤
      2 * (∑ j ∈ Finset.Ico k (n+1), C.wordIncrement w j ω)^2 :=
  changed_le_distance ((C.run n).herm _) (exterior k n) t (hw n)
    (C.exterior_distance hw k n ω)


end Chain

end Mbl.Sun.Sequence
