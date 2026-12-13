module

public import Kpz.Profile.WaveSquareEnvelope
public import Kpz.Profile.WaveSquareLoop

/-!
# Local bounds on random holomorphic functions

For a family with pointwise moment bounds on a circle the Cauchy formula
gives integrable majorants for every power on an inner disk. This works
entry by entry. In particular the matrix products in the observable may
use dependent entries and several complex coordinates.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Set Metric Filter
open scoped Topology ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : Set X}
  {f g : X → Ω → ℂ}

def Dominated (μ : Measure Ω) (s : Set X) (f : X → Ω → ℂ) : Prop :=
  ∀ k : ℕ, ∃ M : Ω → ℝ, Integrable M μ ∧
    ∀ᵐ ω ∂μ, ∀ z ∈ s, ‖f z ω‖^(2*k) ≤ M ω

namespace Dominated

lemma bound (h : Dominated μ s f) [IsFiniteMeasure μ] :
    ∃ M : Ω → ℝ, Integrable M μ ∧ ∀ᵐ ω ∂μ, ∀ z ∈ s, ‖f z ω‖ ≤ M ω := by
  obtain ⟨M,hM,hb⟩ := h 1
  refine ⟨fun ω => 1+M ω,(integrable_const 1).add hM,?_⟩
  filter_upwards [hb] with ω hω
  intro z hz
  have he := hω z hz
  norm_num at he
  nlinarith [sq_nonneg (‖f z ω‖-1)]

lemma constant (μ : Measure Ω) [IsFiniteMeasure μ] (s : Set X) (z : ℂ) :
    Dominated μ s (fun _ _ => z) :=
  fun _ => ⟨_,integrable_const _,.of_forall fun _ _ _ => le_rfl⟩

lemma mono (h : Dominated μ s f) {t : Set X} (ht : t ⊆ s) : Dominated μ t f := by
  intro k
  obtain ⟨M,hM,hb⟩ := h k
  exact ⟨M,hM,hb.mono fun _ hω z hz => hω z (ht hz)⟩

lemma comp (h : Dominated μ s f) {Y : Type*} {t : Set Y} {a : Y → X}
    (ha : MapsTo a t s) : Dominated μ t (fun z ω => f (a z) ω) := by
  intro k
  obtain ⟨M,hM,hb⟩ := h k
  exact ⟨M,hM,hb.mono fun _ hω z hz => hω _ (ha hz)⟩

lemma conjugate (h : Dominated μ s f) :
    Dominated μ s (fun z ω => conj (f z ω)) := by
  simpa only [Dominated,Complex.norm_conj] using h

lemma add (hf : Dominated μ s f) (hg : Dominated μ s g) :
    Dominated μ s (fun z ω => f z ω + g z ω) := by
  intro k
  obtain ⟨M,hM,hm⟩ := hf k
  obtain ⟨N,hN,hn⟩ := hg k
  refine ⟨_, (hM.add hN).const_mul ((2:ℝ)^(2*k)),?_⟩
  filter_upwards [hm,hn] with ω hω hω'
  intro z hz
  have he : ‖f z ω+g z ω‖ ≤ 2*max ‖f z ω‖ ‖g z ω‖ :=
    (norm_add_le _ _).trans (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _))
  refine (pow_le_pow_left₀ (norm_nonneg _) he _).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (add_le_add (hω z hz) (hω' z hz))
  rcases le_total ‖f z ω‖ ‖g z ω‖ with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (by positivity)

lemma mul (hf : Dominated μ s f) (hg : Dominated μ s g) :
    Dominated μ s (fun z ω => f z ω * g z ω) := by
  intro k
  obtain ⟨M,hM,hm⟩ := hf (2*k)
  obtain ⟨N,hN,hn⟩ := hg (2*k)
  refine ⟨_,hM.add hN,?_⟩
  filter_upwards [hm,hn] with ω hω hω'
  intro z hz
  refine le_trans ?_ (add_le_add (hω z hz) (hω' z hz))
  rw [norm_mul,mul_pow,show 2*(2*k) = 2*k*2 by omega,
    pow_mul ‖f z ω‖ (2*k) 2,pow_mul ‖g z ω‖ (2*k) 2]
  nlinarith [sq_nonneg (‖f z ω‖^(2*k) - ‖g z ω‖^(2*k))]

lemma sum [IsFiniteMeasure μ] {ι : Type*} (t : Finset ι) {u : ι → X → Ω → ℂ}
    (h : ∀ i, Dominated μ s (u i)) :
    Dominated μ s (fun z ω => ∑ i ∈ t, u i z ω) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using constant μ s 0
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

end Dominated

variable {n : ℕ} {P Q : X → Ω → MatrixAt n}

def MatrixBound (μ : Measure Ω) (s : Set X) (P : X → Ω → MatrixAt n) :=
  ∀ a b, Dominated μ s (fun z ω => P z ω a b)

lemma MatrixBound.adjoint (h : MatrixBound μ s P) :
    MatrixBound μ s (fun z ω => (P z ω)ᴴ) :=
  fun a b => (h b a).conjugate

lemma MatrixBound.mul [IsFiniteMeasure μ] (h : MatrixBound μ s P) (k : MatrixBound μ s Q) :
    MatrixBound μ s (fun z ω => P z ω * Q z ω) := by
  intro a b
  exact Dominated.sum Finset.univ (fun i => (h a i).mul (k i b))

lemma MatrixBound.normalized [IsFiniteMeasure μ] (h : MatrixBound μ s P) :
    Dominated μ s (fun z ω => Square.normalized (P z ω)) := by
  exact (Dominated.constant μ s (n:ℂ)⁻¹).mul (Dominated.sum Finset.univ (fun i => h i i))

def Local (μ : Measure (Table n)) : Prop :=
  ∀ e o R, MatrixBound μ (closedBall (0:ℂ) R) (fun z A => A.read e o z)

end Kpz.Profile.UniformColour.Certificate.Square.Disk
