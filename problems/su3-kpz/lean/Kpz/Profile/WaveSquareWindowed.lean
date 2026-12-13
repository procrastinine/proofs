module

public import Kpz.Profile.WaveSquareEdgeSize

/-!
# Moment estimates uniform on a fixed time window

A common probability space for different times is unnecessary. The
uniform bounds are stable under products even when the two factors are
dependent. They can therefore be pulled back to a coupling separately
for each time increment.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

variable {I J Ω X E F : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  {μ : I → Measure Ω} {ν : J → Measure X} {f g : I → Ω → E}

structure Windowed (μ : I → Measure Ω) (f : I → Ω → E) : Prop where
  moments : ∀ i, PolynomialMoments (μ i) (f i)
  bound : ∀ k : ℕ, ∃ C : ℝ, ∀ i, (∫ x, ‖f i x‖^k ∂μ i) ≤ C

namespace Windowed

lemma pull (h : Windowed μ f) {a : J → I} {b : J → X → Ω}
    (hp : ∀ j, MeasurePreserving (b j) (ν j) (μ (a j))) :
    Windowed ν (fun j x => f (a j) (b j x)) := by
  refine ⟨fun j => (h.moments (a j)).pull (hp j),?_⟩
  intro k
  obtain ⟨C,hC⟩ := h.bound k
  refine ⟨C,fun j => ?_⟩
  have hm := (h.moments (a j)).powers k
  have he := hC (a j)
  rw [← (hp j).map_eq] at hm he
  rw [integral_map (hp j).measurable.aemeasurable hm.aestronglyMeasurable] at he
  exact he

lemma push {b : I → X → Ω} {ρ : I → Measure X}
    (h : Windowed ρ (fun i x => f i (b i x)))
    (hp : ∀ i, MeasurePreserving (b i) (ρ i) (μ i))
    (hm : ∀ i, AEStronglyMeasurable (f i) (μ i)) : Windowed μ f := by
  refine ⟨fun i => (h.moments i).push (hp i) (hm i),?_⟩
  intro k
  obtain ⟨C,hC⟩ := h.bound k
  refine ⟨C,fun i => ?_⟩
  have hg := (hm i).norm.pow k
  rw [← (hp i).map_eq] at hg ⊢
  rw [integral_map (f:=fun x => ‖f i x‖^k) (hp i).measurable.aemeasurable hg]
  exact hC i

lemma reindex (h : Windowed μ f) (a : J → I) :
    Windowed (fun j => μ (a j)) (fun j => f (a j)) :=
  ⟨fun j => h.moments (a j),fun k =>
    (h.bound k).imp fun _ hC j => hC (a j)⟩

lemma fixed {ρ : Measure Ω} {u : Ω → E} (h : PolynomialMoments ρ u) :
    Windowed (fun _ : I => ρ) (fun _ => u) :=
  ⟨fun _ => h,fun _ => ⟨_,fun _ => le_rfl⟩⟩

lemma mono (h : Windowed μ f) {u : I → Ω → F}
    (hm : ∀ i, AEStronglyMeasurable (u i) (μ i))
    (hb : ∀ i, ∀ᵐ x ∂μ i, ‖u i x‖ ≤ ‖f i x‖) : Windowed μ u := by
  have hi (i : I) := (h.moments i).mono (hm i) (hb i)
  refine ⟨hi,?_⟩
  intro k
  obtain ⟨C,hC⟩ := h.bound k
  refine ⟨C,fun i => le_trans ?_ (hC i)⟩
  exact integral_mono_ae ((hi i).powers k) ((h.moments i).powers k)
    ((hb i).mono fun _ hx => pow_le_pow_left₀ (norm_nonneg _) hx _)

lemma norm (h : Windowed μ f) : Windowed μ (fun i x => ‖f i x‖) :=
  h.mono (fun i => (h.moments i).measurable.norm) (fun i => .of_forall fun _ => by simp)

lemma add (h : Windowed μ f) (hg : Windowed μ g) :
    Windowed μ (fun i x => f i x + g i x) := by
  refine ⟨fun i => (h.moments i).add (hg.moments i),?_⟩
  intro k
  obtain ⟨A,hA⟩ := h.bound k
  obtain ⟨B,hB⟩ := hg.bound k
  refine ⟨2^k*(A+B),fun i => ?_⟩
  have hf := (h.moments i).powers k
  have hj := (hg.moments i).powers k
  have hi := ((h.moments i).add (hg.moments i)).powers k
  refine (integral_mono hi ((hf.add hj).const_mul (2^k)) ?_).trans ?_
  · intro x
    change ‖f i x + g i x‖^k ≤ 2^k * (‖f i x‖^k+‖g i x‖^k)
    have hx : ‖f i x + g i x‖ ≤ 2*max ‖f i x‖ ‖g i x‖ :=
      (norm_add_le _ _).trans (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _))
    refine (pow_le_pow_left₀ (norm_nonneg _) hx _).trans ?_
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases le_total ‖f i x‖ ‖g i x‖ with hh|hh
    · rw [max_eq_right hh]; exact le_add_of_nonneg_left (by positivity)
    rw [max_eq_left hh]
    exact le_add_of_nonneg_right (by positivity)
  rw [integral_const_mul,integral_add' hf hj]
  exact mul_le_mul_of_nonneg_left (add_le_add (hA i) (hB i)) (by positivity)

lemma mul {R : Type*} [NormedRing R] {a b : I → Ω → R}
    (h : Windowed μ a) (k : Windowed μ b) : Windowed μ (fun i x => a i x * b i x) := by
  refine ⟨fun i => (h.moments i).mul (k.moments i),?_⟩
  intro p
  obtain ⟨A,hA⟩ := h.bound (p*2)
  obtain ⟨B,hB⟩ := k.bound (p*2)
  refine ⟨A+B,fun i => ?_⟩
  have hf := (h.moments i).powers (p*2)
  have hg := (k.moments i).powers (p*2)
  have hi := ((h.moments i).mul (k.moments i)).powers p
  refine (integral_mono hi (hf.add hg) ?_).trans ?_
  · intro x
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le (a i x) (b i x)) p).trans ?_
    rw [mul_pow,Pi.add_apply,pow_mul,pow_mul]
    nlinarith [sq_nonneg (‖a i x‖^p - ‖b i x‖^p)]
  rw [integral_add' hf hg]
  exact add_le_add (hA i) (hB i)

lemma constant (μ : I → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] (x : E) :
    Windowed μ (fun _ _ => x) :=
  ⟨fun i => .constant (μ i) x,fun k => ⟨‖x‖^k,fun _ => by simp⟩⟩

end Windowed

end Kpz.Profile.UniformColour.Certificate.Square.Disk
