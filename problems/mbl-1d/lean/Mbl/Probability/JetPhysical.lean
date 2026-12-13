module

public import Mbl.Probability.SmoothState
public import Mbl.Probability.JetCalculus
public import Mbl.Probability.JetSum
public import Mbl.Probability.Crossing

/-!
# Higher-order tests on the actual labelled spectrum

Each selected level must be simple at the test point. Other levels may
coincide. We differentiate the actual weighted frequency, including when
its tensor realization has multiplicities.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Function MeasureTheory
open scoped Topology ContDiff ENNReal

namespace Mbl.Probability

open Jet

universe u

namespace Jet

variable {E α τ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder α]

lemma Table.const_mul {d : α → E} {x : E} {u : Finset α → E → ℝ} (h : Table d x u)
    (a : ℝ) : Table d x (fun S y => a * u S y) := by
  intro i S hi
  exact (h i S hi).mono fun _ he => he.const_mul a

theorem mixed_weighted [Fintype τ] [Fintype α] {x : E} (d : α → E) (S : Finset α)
    (b : τ → ℝ) {u : τ → E → ℝ} (hu : ∀ a, ContDiffAt ℝ (Fintype.card α) (u a) x) :
    mixed d (fun y => ∑ a, b a * u a y) S x = ∑ a, b a * mixed d (u a) S x := by
  have hc : ContDiffAt ℝ (Fintype.card α) (fun y => ∑ a, b a * u a y) x := by fun_prop
  have h := Table.sum univ fun a _ => (table_mixed (hu a) d).const_mul (b a)
  refine ((table_mixed hc d).congr h ?_ S).eq_of_nhds
  simp

end Jet

variable {I α : Type*} [Fintype I] [DecidableEq I] [Fintype α] [LinearOrder α]

/-- A direction for each derivative label, with repetitions allowed. -/
def axes (d : α → I) (a : α) : I → ℝ := Pi.single (d a) 1

omit [Fintype I] [Fintype α] [LinearOrder α] in
lemma axes_line (d : α → I) (a : α) (x : I → ℝ) (t : ℝ) :
    x + t • axes d a = update x (d a) (t + x (d a)) := by
  funext i
  by_cases hi : i = d a <;> simp [axes, hi, add_comm]

namespace SpectralBlock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (L : SpectralBlock I ι)

lemma formula (x : I → ℝ) : L.H x = L.H 0 + ∑ i, (x i : ℂ) • L.B i := by
  let f := fun S : Finset I => fun i => if i ∈ S then x i else 0
  have h (S : Finset I) : L.H (f S) = L.H 0 + ∑ i ∈ S, (x i : ℂ) • L.B i := by
    induction S using Finset.induction_on with
    | empty =>
      have hz : f ∅ = 0 := by ext; simp [f]
      rw [hz, sum_empty, add_zero]
    | @insert i S hi ih =>
      have he : f (insert i S) = update (f S) i (x i) := by
        funext j
        by_cases hj : j = i <;> simp [f, hj]
      have hz : f S i = 0 := by simp [f, hi]
      rw [he, L.line, hz, sub_zero, ih, sum_insert hi]
      abel
  have he : f univ = x := by ext; simp [f]
  simpa only [he] using h univ

lemma contDiffAt_entry (n : ℕ∞ω) (x : I → ℝ) (i j : ι) :
    ContDiffAt ℝ n (fun y => L.H y i j) x := by
  have ho (a : I) : ContDiffAt ℝ n (fun y : I → ℝ => (y a : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (by fun_prop)
  have he (y : I → ℝ) : L.H y i j =
      L.H 0 i j + ∑ a, (y a : ℂ) * L.B a i j := by
    rw [L.formula y]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [funext he]
  fun_prop

/-- Simplicity of one labelled level at the current fields. -/
def SimpleAt (x : I → ℝ) (i : ι) : Prop := ∀ j, j ≠ i → L.levels x j ≠ L.levels x i

theorem smooth_level {x : I → ℝ} {i : ι} (hs : L.SimpleAt x i) {n : ℕ∞ω} (hn : n ≠ 0) :
    ContDiffAt ℝ n (fun y => L.levels y i) x :=
  HasLevels.contDiffAt_level L.spectrum (L.contDiffAt_entry _ x) hn i
    (L.continuous_levels i).continuousAt hs

theorem jet_of_simple [Nonempty α] (d : α → I) {x : I → ℝ} {i : ι} (hs : L.SimpleAt x i) :
    ∃ p : JetState (affine (L.H x) (fun a => L.B (d a))),
      ∀ S, p.energy S = mixed (axes d) (fun y => L.levels y i) S x := by
  have hn : (Fintype.card α : ℕ∞ω) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  obtain ⟨he,v,hv,hu,ha⟩ := HasLevels.smooth_state L.spectrum
    (L.contDiffAt_entry _ x) hn i (L.continuous_levels i).continuousAt hs
  have hl (a : α) (y : I → ℝ) (t : ℝ) :
      L.H (y + t • axes d a) = L.H y + (t : ℂ) • L.B (d a) := by
    rw [axes_line, L.line, add_sub_cancel_right]
  exact ⟨JetState.of_mixed hl he hv hu (Eventually.of_forall ha), fun _ => rfl⟩

variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ] {q : ℝ → ℝ≥0∞}

theorem mixed_measure (d : α → I) (S : Finset α) (hS : S.Nonempty)
    (hμ : ∀ a ∈ S, ConditionalBound μ (d a) q) (c : ℝ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    μ {x | ∃ i, L.SimpleAt x i ∧ |L.levels x i - c| ≤ δ ∧
      η ≤ |mixed (axes d) (fun y => L.levels y i) S x|} ≤
      2 * totalCost (Fintype.card ι) S.card * q (8 * (δ / η) ^ (S.card : ℝ)⁻¹) := by
  let : Nonempty α := hS.to_subtype.map Subtype.val
  refine (measure_mono ?_).trans (jet_detected_measure L.continuous L.hermitian
    (fun a => L.slope_hermitian (d a)) d S hμ (fun a _ x => L.line x (d a)) c hδ hη)
  rintro x ⟨i,hs,hg,hr⟩
  obtain ⟨p,hp⟩ := L.jet_of_simple d hs
  exact ⟨hS,p,by rwa [hp, mixed_empty],by rwa [hp]⟩



variable {τ : Type*} [Fintype τ] {J : τ → Type u} [∀ a, Fintype (J a)] [∀ a, DecidableEq (J a)]

/-- A frequency with arbitrary real weights, including signed sums of
levels from different sectors. Every choice of simple levels is tested
with the same exceptional probability. -/
theorem weighted_mixed_measure (P : ∀ a, SpectralBlock I (J a)) (b : τ → ℝ)
    (d : α → I) (S : Finset α) (hS : S.Nonempty)
    (hμ : ∀ j ∈ S, ConditionalBound μ (d j) q) (c : ℝ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    μ {x | ∃ i : ∀ a, J a, (∀ a, (P a).SimpleAt x (i a)) ∧
      |(∑ a, b a * (P a).levels x (i a)) - c| ≤ δ ∧
      η ≤ |mixed (axes d) (fun y => ∑ a, b a * (P a).levels y (i a)) S x|} ≤
      2 * totalCost (∏ a, Fintype.card (J a)) S.card *
        q (8 * (δ / η) ^ (S.card : ℝ)⁻¹) := by
  let : Nonempty α := hS.to_subtype.map Subtype.val
  have hn : (Fintype.card α : ℕ∞ω) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine (measure_mono ?_).trans (jet_sum_detected_measure
    (H := fun a => (P a).H) (C := fun a j => (P a).B (d j))
    (fun a => (P a).continuous) (fun a => (P a).hermitian)
    (fun a j => (P a).slope_hermitian (d j)) d S hS hμ
    (fun a j _ x => (P a).line x (d j)) b c hδ hη)
  rintro x ⟨i,hs,hg,hr⟩
  choose p hp using fun a => (P a).jet_of_simple d (hs a)
  rw [mixed_weighted (u := fun a y => (P a).levels y (i a)) (axes d) S b
    (fun a => (P a).smooth_level (hs a) hn)] at hr
  exact ⟨p,by simpa only [hp, mixed_empty] using hg,by simpa only [hp] using hr⟩

/-- Union over all ordered coordinate choices. Repetitions are included. -/
theorem weighted_order_measure (P : ∀ a, SpectralBlock I (J a)) (b : τ → ℝ)
    (k : ℕ) (hk : 0 < k) (hμ : ∀ j, ConditionalBound μ j q) (c : ℝ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    μ {x | ∃ (d : Fin k → I) (i : ∀ a, J a), (∀ a, (P a).SimpleAt x (i a)) ∧
      |(∑ a, b a * (P a).levels x (i a)) - c| ≤ δ ∧
      η ≤ |mixed (axes d) (fun y => ∑ a, b a * (P a).levels y (i a)) univ x|} ≤
      (Fintype.card I : ℝ≥0∞) ^ k * (2 * totalCost (∏ a, Fintype.card (J a)) k *
        q (8 * (δ / η) ^ (k : ℝ)⁻¹)) := by
  let : NeZero k := ⟨hk.ne'⟩
  let W := fun d : Fin k → I => {x | ∃ i : ∀ a, J a, (∀ a, (P a).SimpleAt x (i a)) ∧
      |(∑ a, b a * (P a).levels x (i a)) - c| ≤ δ ∧
      η ≤ |mixed (axes d) (fun y => ∑ a, b a * (P a).levels y (i a)) univ x|}
  have hc (d : Fin k → I) : μ (W d) ≤ 2 * totalCost (∏ a, Fintype.card (J a)) k *
      q (8 * (δ / η) ^ (k : ℝ)⁻¹) := by
    simpa only [W, card_univ, Fintype.card_fin] using weighted_mixed_measure P b d univ
      univ_nonempty (fun j _ => hμ (d j)) c hδ hη
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le univ W).trans
    ((sum_le_sum (fun d _ => hc d)).trans_eq ?_))
  · rintro x ⟨d,hd⟩
    exact Set.mem_iUnion₂.mpr ⟨d,mem_univ _,hd⟩
  · simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow]

end SpectralBlock

end Mbl.Probability
