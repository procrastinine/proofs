module

public import Mbl.Heisenberg.Preparation.Pivot
public import Mbl.Heisenberg.Assembly.Measurable

/-!
# Assembling the choices on the field mesh
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Rotation

open Spectral Metric Filter
open scoped Topology

namespace CoreProblem

open Matrix hiding zpow_neg zpow_mul

open Classical

variable {u : ℝ} {r : ℕ} {I M J : Finset ℤ} {v x y : Sample} {m : Mesh u r}
    {P : CoreProblem u I M J}

/-- A fixed reference for each usable label. The final operators depend
on the sample via its countable label and the analytic formula within
that cell. -/
structure Atlas (P : CoreProblem u I M J) (m : Mesh u r) (v : Sample) where
  chart : ∀ l, P.Usable m v l → P.Chart r v
  cell : ∀ l hl, label m J (chart l hl).center = l

namespace Atlas

variable (A : P.Atlas m v) (h : Size u r J)

def basisAt (l : Label J) (x : Sample) : Op I :=
  if hl : P.Usable m v l then (A.chart l hl).basis x else 1

def levelAt (l : Label J) (x : Sample) (i : Config I) : ℝ :=
  if hl : P.Usable m v l then (A.chart l hl).level x i else 0

def basis (x : Sample) : Op I :=
  if x ∈ P.active then A.basisAt (label m J x) x else 1

def level (x : Sample) := A.levelAt (label m J x) x

lemma basis_measurable : Measurable[localSpace field J] A.basis := by
  let _ : MeasurableSpace Sample := localSpace field J
  refine Measurable.ite P.measurable
    (Windows.select_measurable A.basisAt (label_measurable m J) ?_) measurable_const
  intro l
  unfold basisAt
  by_cases hl : P.Usable m v l
  · simp only [dite_eq_left hl]
    exact (A.chart l hl).basis_measurable
  simp only [dite_eq_right hl]
  exact measurable_const

lemma level_measurable (i : Config I) :
    Measurable[localSpace field J] (fun x => A.level x i) := by
  let _ : MeasurableSpace Sample := localSpace field J
  refine Windows.select_measurable (fun l x => A.levelAt l x i) (label_measurable m J) ?_
  intro l
  by_cases hl : P.Usable m v l
  · simp only [levelAt,dite_eq_left hl]
    exact (A.chart l hl).level_measurable _
  simp only [levelAt,dite_eq_right hl]
  exact measurable_const

lemma here {l : Label J} (hl : P.Usable m v l) (hx : x ∈ P.active) (he : label m J x = l) :
    (A.chart l hl).Here m x := ⟨hx,same_label m (he.trans (A.cell l hl).symm)⟩

lemma basis_eq {l : Label J} (hl : P.Usable m v l) (hx : x ∈ P.active) (he : label m J x = l) :
    A.basis x = (A.chart l hl).basis x := by
  rw [basis,ite_eq_left hx,he,basisAt,dite_eq_left hl]

lemma level_eq {l : Label J} (hl : P.Usable m v l) (he : label m J x = l) :
    A.level x = (A.chart l hl).level x := by
  funext i
  rw [level,he,levelAt,dite_eq_left hl]

include h

lemma unit_conserve (x : Sample) :
    A.basis x ∈ unitary (Op I) ∧ Commute (A.basis x) (totalUp I) := by
  by_cases hx : x ∈ P.active
  · by_cases hl : P.Usable m v (label m J x)
    · rw [A.basis_eq hl hx rfl]
      exact ⟨(A.chart _ hl).unit h (A.here hl hx rfl),
        (A.chart _ hl).preserves h (A.here hl hx rfl)⟩
    · rw [basis,ite_eq_left hx,basisAt,dite_eq_right hl]
      exact ⟨one_mem _,Commute.one_left _⟩
  rw [basis,ite_eq_right hx]
  exact ⟨one_mem _,Commute.one_left _⟩

lemma diagonal (hx : x ∈ P.active) (hn : x ∉ P.fault m v) :
    coords (A.basis x) (P.matrix x) = realDiag (A.level x) := by
  have hl := P.usable_of_not_fault m hx hn
  rw [A.basis_eq hl hx rfl,A.level_eq hl rfl]
  exact (A.chart _ hl).diagonal h (A.here hl hx rfl)

lemma regularity (hx : x ∈ P.active) (hn : x ∉ P.fault m v) (hy : y ∈ P.active)
    (he : m.same J x y) :
    (∀ i, |A.level x i - A.level y i| ≤ u^4 * spread I x y + (u^4)⁻¹ * spread M x y) ∧
    ∀ a : ℝ, 0 ≤ a → (∀ z ∈ J, |x z-y z| ≤ a) →
      ‖A.basis x - A.basis y‖ ≤ u^(10*corePower r) * a := by
  have hl := P.usable_of_not_fault m hx hn
  have he' := (label_eq m he).symm
  rw [A.basis_eq hl hx rfl,A.basis_eq hl hy he',A.level_eq hl rfl,A.level_eq hl he']
  have h₁ := A.here hl hx rfl
  have h₂ := A.here hl hy he'
  exact ⟨(A.chart _ hl).level_bound h h₁ h₂,fun _ => (A.chart _ hl).basis_bound h h₁ h₂⟩

lemma pivot (hv : Unit J v) (s t : Config I) (hst : s ≠ t) :
    ∃ p : Sample → ℤ, Measurable p ∧
    ∀ x ∈ P.active, x ∉ P.fault m v → p x ∈ I ∧
      ∀ y ∈ P.active, y ∉ P.fault m v → m.same J x y →
        (u^(2*corePower r))⁻¹ * |x (p x)-y (p x)| ≤
          |(A.level x s - A.level x t)-(A.level y s - A.level y t)| +
          u^4 * spread ((I ∪ M).erase (p x)) x y := by
  choose p hp using fun l (hl : P.Usable m v l) => (A.chart l hl).pivot (m := m) h hv hst
  let q := fun l => if hl : P.Usable m v l then (p l hl).val else 0
  have hq : Measurable q := fun _ _ => (Set.to_countable _).measurableSet
  refine ⟨fun x => q (label m J x), hq.comp
    ((label_measurable m J).mono (localSpace_le field_le _) le_rfl),?_⟩
  intro x hx hn
  have hl := P.usable_of_not_fault m hx hn
  simp only [q,dite_eq_left hl]
  refine ⟨(p _ hl).property,fun y hy _ he => ?_⟩
  have he' := (label_eq m he).symm
  rw [A.level_eq hl rfl,A.level_eq hl he']
  exact hp _ hl _ _ (A.here hl hx rfl) (A.here hl hy he')

def solution (h : Size u r J) (hv : Direction u I J v) : CoreSolution P m where
  fault := P.fault m v
  fault_meas := P.fault_measurable m v
  fault_bound := P.fault_bound h m hv
  E := A.level
  U := A.basis
  E_meas := A.level_measurable
  U_meas := A.basis_measurable
  unit x := (A.unit_conserve h x).1
  conserve x := (A.unit_conserve h x).2
  diag _ hx hn := A.diagonal h hx hn
  E_bound _ hx hn _ hy _ he := (A.regularity h hx hn hy he).1
  U_bound _ hx hn _ hy _ he := (A.regularity h hx hn hy he).2
  pivot := A.pivot h hv.1

end Atlas

end CoreProblem

/-- Every controlled core admits a measurable, charge-preserving
diagonalization away from the stated exceptional event. The constants
are uniform over all allowed field dependence of the perturbation. -/
theorem core_estimate : CoreEstimate := by
  intro u r hu hr hpow I M J hJ P m
  have h : CoreProblem.Size u r J := ⟨hu,hr,hpow,hJ⟩
  obtain ⟨v,hv⟩ := P.exists_direction h
  choose C hc using fun l (hl : P.Usable m v l) => P.chart_exists h hl
  let A : P.Atlas m v := ⟨C,hc⟩
  exact ⟨A.solution h hv⟩

end Rotation

end Mbl.Heisenberg
