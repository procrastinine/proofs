module

public import Mbl.Localization.SharpIntervals

/-!
# All intervals and all distances from one site

A single probability estimate gives decay to every site beyond a
specified radius. The estimate is uniform in the interval and in its
eigenbasis. In particular it applies at radius zero, which is useful for
constructing a conserved spin near the measured spin in every volume.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix MeasureTheory
open scoped ENNReal

open Mbl.Probability

namespace Extension

variable {A : Matrix ℤ ℤ ℝ} {i k : ℤ} {M ρ β s ε g q b : ℝ}
    {x : ℤ → ℝ} {μ : Measure (ℤ → ℝ)} [IsProbabilityMeasure μ]

theorem AllIntervals.swap (h : AllIntervals A x i k q) : AllIntervals A x k i q := by
  intro a b u v hu hv U
  have he : U.overlap u v = U.overlap v u := Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [he]
  exact h a b v u hv hu U

/-- Correlations to all sites outside a radius, in every interval. -/
def Centered (A : Matrix ℤ ℤ ℝ) (x : ℤ → ℝ) (i : ℤ) (q : ℝ) (R : ℕ) : Prop :=
  ∀ k, R < distance id i k → AllIntervals A x i k (q ^ distance id i k)

/-- A collection of pairwise events seen from a common center. -/
def Paired (P : ℤ → ℤ → (ℤ → ℝ) → Prop) (i : ℤ) (R : ℕ) (x : ℤ → ℝ) : Prop :=
  ∀ u v : ℤ, u < v → (u = i ∨ v = i) → R < span u v → P u v x

omit [IsProbabilityMeasure μ] in
/-- A uniform geometric bound at individual ordered pairs can be summed
over both directions of the line. -/
theorem paired_measure (P : ℤ → ℤ → (ℤ → ℝ) → Prop) (hb : 0 ≤ b) (hb' : b < 1)
    (h : ∀ i k : ℤ, i < k → μ {x | ¬ P i k x} ≤ ENNReal.ofReal (b ^ span i k))
    (i : ℤ) (R : ℕ) :
    μ {x | ¬ Paired P i R x} ≤ ENNReal.ofReal (2 * b ^ (R + 1) / (1 - b)) := by
  let r (n : ℕ) := R + 1 + n
  let E (n : ℕ) := {x | ¬ P i (i + r n) x} ∪ {x | ¬ P (i - r n) i x}
  have hs : HasSum (fun n : ℕ => 2 * b ^ r n) (2 * b ^ (R + 1) / (1 - b)) := by
    simpa only [r, pow_add, ← mul_assoc, div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one hb hb').mul_left (2 * b ^ (R + 1))
  have he (n : ℕ) : μ (E n) ≤ ENNReal.ofReal (2 * b ^ r n) := by
    have ht : (0 : ℤ) < r n := by unfold r; omega
    have hh := h i (i + r n) (by omega)
    have hl := h (i - r n) i (by omega)
    rw [show span i (i + r n) = r n by unfold span; omega] at hh
    rw [show span (i - r n) i = r n by unfold span; omega] at hl
    exact (measure_union_le _ _).trans ((add_le_add hh hl).trans_eq
      (by rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]))
  refine (measure_mono ?_).trans ((measure_iUnion_le E).trans ?_)
  · intro y hy
    by_contra hn
    apply hy
    intro u v huv hi hs'
    let n := span u v - (R + 1)
    have hr : r n = span u v := by unfold r n; omega
    have hne : y ∉ E n := fun he => hn (Set.mem_iUnion.mpr ⟨n, he⟩)
    unfold span at hr
    rcases hi with he | he
    · have hp : P i (i + r n) y := by_contra fun ht => hne (Or.inl ht)
      rwa [← he, show u + r n = v by omega] at hp
    · have hp : P (i - r n) i y := by_contra fun ht => hne (Or.inr ht)
      rwa [← he, show v - r n = u by omega] at hp
  · refine (tsum_le_tsum he).trans_eq ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable, hs.tsum_eq]

omit [IsProbabilityMeasure μ] in
theorem centered_measure (hb : 0 ≤ b) (hb' : b < 1)
    (h : ∀ i k : ℤ, i < k →
      μ {x | ¬ AllIntervals A x i k (q ^ span i k)} ≤ ENNReal.ofReal (b ^ span i k))
    (i : ℤ) (R : ℕ) :
    μ {x | ¬ Centered A x i q R} ≤ ENNReal.ofReal (2 * b ^ (R + 1) / (1 - b)) := by
  refine (measure_mono ?_).trans (paired_measure
    (fun i k x => AllIntervals A x i k (q ^ span i k)) hb hb' h i R)
  intro y hy hp
  apply hy
  intro k hk
  rcases lt_trichotomy i k with hlt | rfl | hgt
  · have he : distance id i k = span i k := by simp only [distance, id_eq, span]; omega
    rw [he] at hk ⊢
    exact hp i k hlt (.inl rfl) hk
  · simp at hk
  · have he : distance id i k = span k i := by simp only [distance, id_eq, span]; omega
    rw [he] at hk ⊢
    exact AllIntervals.swap (hp k i hgt (.inr rfl) hk)

/-- Near-optimal decay at every distance outside the specified radius,
simultaneously for all intervals through the center. -/
theorem centered_sharp (ha : Background A g)
    (hμ : ∀ j, ConditionalBound μ j (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1)
    (hM : 0 ≤ M) (hg : 0 < g) (hε : 0 < ε) (hw : Weak M ρ β s ε g)
    (hb : g ^ (ε * s * β / 32) < 1) (hm : ∀ᵐ y ∂μ, ∀ j, |A j j + y j| ≤ M)
    (i : ℤ) (R : ℕ) :
    let b := g ^ (ε * s * β / 32)
    μ {x | ¬ Centered A x i (g ^ (1 - ε)) R} ≤
      ENNReal.ofReal (2 * b ^ (R + 1) / (1 - b)) := by
  refine centered_measure (by positivity) hb ?_ i R
  intro u v huv
  refine (measure_mono_ae ?_).trans
    (sharp_intervals ha huv (fun j _ => hμ j) hρ hs hsβ hβ hM hg hε hw)
  exact hm.mono fun _ hx hbad => ⟨fun j _ => hx j, hbad⟩

end Extension

end Mbl.Localization
