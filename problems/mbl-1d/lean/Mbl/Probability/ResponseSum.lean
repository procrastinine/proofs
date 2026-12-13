module

public import Mbl.Probability.Response

/-!
# Combining two-parameter responses

Products of overlaps represent sums of energies. The product rule then
combines the directional responses without any control on derivatives
of the individual overlaps. Each extra summand increases the rank bound
by a fixed multiple of its own rank.
-/

@[expose] public section
noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace Mbl.Probability

variable {X : Type*}

/-- The four real functions are the energy, its rate in a second
parameter, its rate in s, and its mixed rate. The condition only asks
for an algebraic response with these diagonal entries. -/
def RealTest (s e a m b : X → ℝ) (D : ℕ) : Prop :=
  ∃ P : Response ℝ s e a D, (∀ x, P.M x x = m x) ∧ ∀ x, P.second x x = b x

namespace RealTest

variable {s e a m b e' a' m' b' : X → ℝ} {D D' : ℕ}

lemma zero (s : X → ℝ) : RealTest s 0 0 0 0 1 := by
  let P : Response ℝ s 0 0 1 :=
    { R := fun _ _ => 1
      M := fun _ _ => 0
      S := fun _ _ => 0
      N := fun _ _ => 0
      unit := fun _ => rfl
      bound := fun _ _ => (norm_one (α := ℝ)).le
      energy := by simp
      rate := by simp
      rankR := KernelRank.const _
      rankM := KernelRank.const _
      rankS := KernelRank.const _
      rankN := KernelRank.const _ }
  exact ⟨P, fun _ => rfl, by simp [Response.second, P]⟩

lemma mul_const (h : RealTest s e a m b D) (c : ℝ) :
    RealTest s (fun x => c * e x) (fun x => c * a x)
      (fun x => c * m x) (fun x => c * b x) D := by
  obtain ⟨P, hp, hp'⟩ := h
  let Q : Response ℝ s (fun x => c * e x) (fun x => c * a x) D :=
    { R := P.R
      M := fun x y => c * P.M x y
      S := P.S
      N := fun x y => c * P.N x y
      unit := P.unit
      bound := P.bound
      energy := by
        intro x y
        have h := P.energy x y
        simp only [RCLike.ofReal_real_eq_id, id] at h ⊢
        linear_combination c * h
      rate := by
        intro x y
        have h := P.rate x y
        simp only [RCLike.ofReal_real_eq_id, id] at h ⊢
        linear_combination c * h
      rankR := P.rankR
      rankM := P.rankM.mul_const _
      rankS := P.rankS
      rankN := P.rankN.mul_const _ }
  refine ⟨Q, fun x => congrArg (c * ·) (hp x), fun x => ?_⟩
  dsimp only [Response.second, Q]
  rw [← hp', Response.second]
  ring

lemma add (h : RealTest s e a m b D) (h' : RealTest s e' a' m' b' D') :
    RealTest s (e + e') (a + a') (m + m') (b + b') (4 * D * D') := by
  obtain ⟨P, hp, hp'⟩ := h
  obtain ⟨Q, hq, hq'⟩ := h'
  have h1 : D * D' ≤ 4 * D * D' := by rw [mul_assoc]; omega
  have h2 : D * D' + D * D' ≤ 4 * D * D' := by rw [mul_assoc]; omega
  let T : Response ℝ s (e + e') (a + a') (4 * D * D') :=
    { R := fun x y => P.R x y * Q.R x y
      M := fun x y => P.M x y * Q.R x y + P.R x y * Q.M x y
      S := fun x y => P.S x y * Q.R x y + P.R x y * Q.S x y
      N := fun x y => P.N x y * Q.R x y + P.M x y * Q.S x y +
        P.S x y * Q.M x y + P.R x y * Q.N x y
      unit := by simp [P.unit, Q.unit]
      bound := fun x y => by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (Q.bound x y)).trans (P.bound x y)
      energy := by
        intro x y
        have e₁ := P.energy x y
        have e₂ := Q.energy x y
        simp only [Pi.add_apply, RCLike.ofReal_real_eq_id, id] at e₁ e₂ ⊢
        linear_combination Q.R x y * e₁ + P.R x y * e₂
      rate := by
        intro x y
        have e₁ := P.energy x y
        have e₂ := Q.energy x y
        have r₁ := P.rate x y
        have r₂ := Q.rate x y
        simp only [Pi.add_apply, RCLike.ofReal_real_eq_id, id] at e₁ e₂ r₁ r₂ ⊢
        linear_combination Q.R x y * r₁ + Q.S x y * e₁ + P.S x y * e₂ + P.R x y * r₂
      rankR := (P.rankR.mul Q.rankR).mono h1
      rankM := ((P.rankM.mul Q.rankR).add (P.rankR.mul Q.rankM)).mono h2
      rankS := ((P.rankS.mul Q.rankR).add (P.rankR.mul Q.rankS)).mono h2
      rankN := ((((P.rankN.mul Q.rankR).add (P.rankM.mul Q.rankS)).add
        (P.rankS.mul Q.rankM)).add (P.rankR.mul Q.rankN)).mono (by rw [mul_assoc]; omega) }
  refine ⟨T, fun x => ?_, fun x => ?_⟩
  · simp [T, P.unit, Q.unit, hp, hq]
  · rw [Pi.add_apply, ← hp', ← hq']
    simp only [Response.second, T, P.unit, Q.unit]
    ring

lemma sum {I : Type*} (T : Finset I) (e a m b : I → X → ℝ)
    (h : ∀ i ∈ T, RealTest s (e i) (a i) (m i) (b i) D) :
    RealTest s (fun x => ∑ i ∈ T, e i x) (fun x => ∑ i ∈ T, a i x)
      (fun x => ∑ i ∈ T, m i x) (fun x => ∑ i ∈ T, b i x) ((4 * D) ^ T.card) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp
    exact zero s
  | @insert i U hi ih =>
    simp only [sum_insert hi, card_insert_of_notMem hi, pow_succ', mul_assoc]
    have h' := (h i (mem_insert_self ..)).add
      (ih fun j hj => h j (mem_insert_of_mem hj))
    rw [mul_assoc] at h'
    exact h'

variable {μ : Measure ℝ} {q : ℝ → ℝ≥0∞} {δ η : ℝ}

theorem value_measure (h : RealTest s e a m b D) (hμ : IntervalBound μ q)
    (c : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    μ (s '' {x | |e x - c| ≤ δ ∧ η ≤ |m x|}) ≤
      2 * D * q (8 * δ / η) := by
  obtain ⟨P, hp, _⟩ := h
  simpa only [hp, Real.norm_eq_abs] using P.value_measure hμ c hδ hη

theorem derivative_measure (h : RealTest s e a m b D) (hμ : IntervalBound μ q)
    (c : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    μ (s '' {x | |a x - c| ≤ δ ∧ η ≤ |b x|}) ≤
      4 * (D : ℝ≥0∞) ^ 2 * q (8 * δ / η) := by
  obtain ⟨P, _, hp⟩ := h
  simpa only [hp, Real.norm_eq_abs] using P.derivative_measure hμ c hδ hη

end RealTest

end Mbl.Probability
