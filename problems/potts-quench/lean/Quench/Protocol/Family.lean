module

public import Quench.Protocol.Fractional

/-!
# Families satisfying a common thermal cap

The Hilbert spaces, spectra and fields may all vary with the
index. A single moment growth estimate at equally spaced even
orders yields the hypotheses of the abstract thermal comparison
theorem. The controls and durations can then vary continuously
in an arbitrary parameter space.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

universe u

structure Family (ι κ : Type*) where
  space : ι → Type u
  [normed : ∀ i, NormedAddCommGroup (space i)]
  [inner : ∀ i, InnerProductSpace ℂ (space i)]
  [finite : ∀ i, FiniteDimensional ℂ (space i)]
  ref : ∀ i, Density (space i)
  marks : ∀ i, κ → space i →ₗ[ℂ] space i
  C : ℝ
  b : ℝ
  cap : ∀ i, ThermalFields (ref i) (marks i) C b

attribute [instance] Family.normed Family.inner Family.finite

variable {ι κ : Type*} {n : ℕ}

def thermalSchedule (κ : Type*) (n : ℕ) : Schedule κ (Fin n) (ℕ → κ → ℝ) where
  initial c := shiftSource (c 0)
  mixed c := mixedSource c

theorem continuous_extendTimes (n : ℕ) :
    Continuous (@extendTimes n) := by
  apply continuous_pi
  intro i
  unfold extendTimes
  split <;> fun_prop

namespace Family

variable (A : Family ι κ) {l : Filter ι}

def data (i : ι) := records (A.ref i) (A.marks i)

theorem symmetry (i : ι) (j : κ) : (A.marks i j).IsSymmetric := (A.cap i).symmetric j

theorem faithful (i : ι) : (A.ref i).Faithful := (A.cap i).faithful

theorem angle [Nonempty ι] : AngleBound A.data (A.C*4^A.b) A.b :=
  angleBound_of_thermal A.cap

theorem domination [Nonempty ι] :
    Dominated A.data (orderEnvelope (A.C*4^A.b) A.b) := A.angle.dominated

theorem stable : StableWords l A.data := stableWords_of_thermal (.of_forall A.cap)

variable [Fintype κ]

def prep (i : ι) (v : κ → ℝ) : Density (A.space i) :=
  gibbs (A.ref i) (field_symmetric (A.symmetry i) v)

def ratio (v : κ → ℝ) (i : ι) := gibbsRatio (A.ref i) (field_symmetric (A.symmetry i) v)

theorem shift (v : κ → ℝ) (i : ι) :
    GibbsShift (A.ref i) (A.prep i v) (field (A.marks i) v) (-1) (A.ratio v i) :=
  gibbs_shift _ _

theorem series (v : κ → ℝ) (i : ι) :
    FieldSeries A.data i (A.ref i) (field (A.marks i) v) ‖v‖ :=
  series_of_field (A.faithful i) (A.symmetry i) rfl le_rfl

theorem pressure [Nonempty ι] (v : κ → ℝ) :
    Pressure l A.data (shiftSource v) (A.ratio v) :=
  pressure_of_gibbs A.angle (norm_nonneg v) A.faithful (A.series v) (A.shift v)
    ⟨_,shiftSource_bound le_rfl⟩ (fun i => ratio_static (A.faithful i) (A.symmetry i) v)

def auxiliary (c : ℕ → κ → ℝ) (n : ℕ) (e : ℝ) (i : ι) (z : Fin n → ℂ) :=
  fractionalTrace (A.ref i) (A.prep i (c 0)) (A.symmetry i) c e z

def echo (n : ℕ) (i : ι) (y : (ℕ → κ → ℝ) × (Fin n → ℝ)) :=
  (A.prep i (y.1 0)).echo
    (echoUnitary (A.ref i) (A.symmetry i) y.1 (extendTimes y.2) n)

theorem ratio_bound (c : ℕ → κ → ℝ) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i, ∀ j : Fin n, Real.log (A.ratio (c (j.val+1)) i) ≤ M := by
  let D := fun j : Fin n =>
    2 + (2 * (A.C*4^A.b * normalizer A.b * Fintype.card κ * ‖c (j.val+1)‖)) ^ ((1-A.b)⁻¹)
  obtain ⟨M,hM⟩ := Finite.exists_le D
  refine ⟨max 0 M,le_max_left _ _,fun i j => ?_⟩
  exact ((A.cap i).pressure (v := c (j.val+1)) le_rfl).trans
    ((hM j).trans (le_max_right _ _))

theorem prepared [Nonempty ι] (c : ℕ → κ → ℝ) (n : ℕ) :
    Prepared l A.data (shiftSource (c 0)) (A.ratio (c 0)) (mixedSource c)
      (A.auxiliary c n) (fun i t => A.echo n i (c,t)) where
  pressure := A.pressure _
  tube e he := by
    obtain ⟨M,hM,h⟩ := A.ratio_bound c n
    exact fractional_tube c A.symmetry he.1 (he.2.le.trans (by norm_num)) hM A.faithful
      (fun i => (A.shift (c 0) i).faithful) (.of_forall h)
  expansion e he u hu := ⟨mixedSource_bounded c e u,fun i =>
    fractional_expansion c (A.symmetry i) (A.faithful i) (fun j => (hu.1 j).le)
      hu.2.le (he.2.le.trans (by norm_num))⟩
  replace := by
    refine replaceable_of_gibbs A.angle (norm_nonneg (c 0)) A.faithful (A.series (c 0))
      (A.shift (c 0)) (fun i t => echoUnitary (A.ref i) (A.symmetry i) c (extendTimes t) n) ?_
    intro e _ i t
    have ht := fractionalTrace_real (A.symmetry i) c (extendTimes t) (A.shift (c 0) i).faithful
      (A.faithful i) e n
    rw [times_extend] at ht
    exact ht

theorem experiment [Nonempty ι] (n : ℕ) :
    Experiment l A.data (thermalSchedule κ n) (A.echo n) where
  stable :=
    stable_echo (Y := (ℕ → κ → ℝ) × (Fin n → ℝ)) (H := A.space)
      (ρ := A.ref) (X := A.marks) (c := Prod.fst) (t := fun y => extendTimes y.2)
      (K := fun _ => fieldScale κ (A.C*4^A.b) A.b 1) (b := A.b) (l := l)
      A.symmetry (σ := fun i y => A.prep i (y.1 0))
      continuous_fst ((continuous_extendTimes n).comp continuous_snd) n
      (.of_forall fun i => (A.cap i).sources)
      (.of_forall fun i y => ⟨_,A.shift (y.1 0) i⟩)
  preparation c := ⟨A.ratio (c 0),A.auxiliary c n,A.prepared (l := l) c n⟩

end Family

end Quench.Protocol
end
