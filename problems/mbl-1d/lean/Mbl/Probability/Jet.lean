module

public import Mbl.Probability.JetCost

/-!
# Concentration for a finite collection of derivatives

For two independently chosen eigenvectors, differentiating the energy
difference times the overlap gives a triangular system indexed by subsets.
We solve it after multiplying by enough powers of the original overlap.
The resulting kernel gives an interval cover even if some overlaps vanish.
-/

@[expose] public section
noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace Mbl.Probability

variable {X α 𝕜 : Type*} [DecidableEq α] [RCLike 𝕜]

/-- The label set α distinguishes occurrences of derivatives, so two labels
may describe the same direction. Index x records a choice of state at s x.
R records overlaps and M records matrix elements in the direction s. -/
structure JetResponse (𝕜 : Type*) [RCLike 𝕜]
    (s : X → ℝ) (f : Finset α → X → ℝ) (D : ℕ) where
  R : Finset α → X → X → 𝕜
  M : Finset α → X → X → 𝕜
  unit : ∀ x, R ∅ x x = 1
  stationary : ∀ T, T ≠ ∅ → ∀ x, R T x x = 0
  bound : ∀ x y, ‖R ∅ x y‖ ≤ 1
  rankR : ∀ T, KernelRank (R T) (2 ^ T.card * D)
  rankM : ∀ T, KernelRank (M T) (2 ^ T.card * D)
  energy : ∀ S x y, ((s x - s y : ℝ) : 𝕜) * M S x y =
    ∑ T ∈ S.powerset, ((f (S \ T) x - f (S \ T) y : ℝ) : 𝕜) * R T x y

namespace JetResponse

variable {s : X → ℝ} {f : Finset α → X → ℝ} {D : ℕ} (P : JetResponse 𝕜 s f D)

/-- The numerator after clearing all powers of the overlap. On the
diagonal the overlap is one and all of its derivatives are zero. -/
theorem kernel (S : Finset α) :
    ∃ K : X → X → 𝕜, KernelRank K (Jet.cost D S.card) ∧ (∀ x, K x x = P.M S x x) ∧
      ∀ x y, ((s x - s y : ℝ) : 𝕜) * K x y =
        ((f S x - f S y : ℝ) : 𝕜) * P.R ∅ x y ^ (S.card + 1) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let U := S.powerset.erase ∅
    have ih' := fun T (hT : T ∈ U) => ih (S \ T) (sdiff_ssubset
      (mem_powerset.mp (mem_erase.mp hT).2) (nonempty_iff_ne_empty.mpr (mem_erase.mp hT).1))
    choose! K hK hd he using ih'
    let L := fun T x y => P.R ∅ x y ^ (T.card - 1) * P.R T x y * K T x y
    refine ⟨fun x y => P.R ∅ x y ^ S.card * P.M S x y - ∑ T ∈ U, L T x y, ?_, ?_, ?_⟩
    · have h0 : KernelRank (P.R ∅) D := by simpa using P.rankR ∅
      refine KernelRank.mono (KernelRank.sub ((h0.pow _).mul (P.rankM _))
        (KernelRank.sum (K := L) U _ ?_)) (Jet.cost_bound D S)
      exact fun T hT => ((h0.pow _).mul (P.rankR _)).mul (hK T hT)
    · intro x
      have hz : ∑ T ∈ U, L T x x = 0 := by
        refine sum_eq_zero fun T hT => ?_
        simp only [L, P.stationary T (mem_erase.mp hT).1 x, mul_zero, zero_mul]
      simp [P.unit, hz]
    · intro x y
      let a := fun T => ((f T x - f T y : ℝ) : 𝕜)
      have hL (T : Finset α) (hT : T ∈ U) :
          ((s x - s y : ℝ) : 𝕜) * L T x y =
            P.R ∅ x y ^ S.card * (a (S \ T) * P.R T x y) := by
        obtain ⟨ht, hs⟩ := mem_erase.mp hT
        have hcard := card_pos.mpr (nonempty_iff_ne_empty.mpr ht)
        have hsub := mem_powerset.mp hs
        have hle := card_le_card hsub
        have hp : S.card = (T.card - 1) + ((S \ T).card + 1) := by
          rw [card_sdiff_of_subset hsub]
          omega
        dsimp [L, a]
        rw [mul_left_comm, he T hT, hp, pow_add]
        ring
      rw [mul_sub, mul_left_comm, P.energy, ← add_sum_erase _ _ (empty_mem_powerset S),
        sdiff_empty, mul_add, mul_sum, mul_sum]
      have hh := sum_congr (s₁ := U) rfl hL
      dsimp only [U, a] at hh ⊢
      rw [hh, add_sub_cancel_right, pow_succ]
      ring

theorem bounded_kernel (S : Finset α) :
    ∃ K : X → X → 𝕜, KernelRank K (Jet.cost D S.card) ∧ (∀ x, K x x = P.M S x x) ∧
      ∀ x y, ‖K x y‖ * |s x - s y| ≤ |f S x - f S y| := by
  obtain ⟨K, hr, hd, hc⟩ := P.kernel S
  refine ⟨K, hr, hd, fun x y => ?_⟩
  rw [mul_comm, ← RCLike.norm_ofReal (K := 𝕜), ← norm_mul, hc, norm_mul,
    RCLike.norm_ofReal, norm_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) (P.bound x y))

variable {μ : Measure ℝ} {q : ℝ → ℝ≥0∞} {δ η : ℝ}

theorem cover (S : Finset α) (c : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ t : Finset ℝ, t.card ≤ 2 * Jet.cost D S.card ∧
      s '' {x | |f S x - c| ≤ δ ∧ η ≤ ‖P.M S x x‖} ⊆
        ⋃ z ∈ t, Set.Icc (z - 4 * δ / η) (z + 4 * δ / η) := by
  let E := {x | |f S x - c| ≤ δ ∧ η ≤ ‖P.M S x x‖}
  obtain ⟨K, hr, hd, hc⟩ := P.bounded_kernel S
  have hx (x y : E) : ‖K x y‖ * |s x - s y| ≤ 2 * δ := by
    refine (hc _ _).trans ((abs_sub_le _ c _).trans ?_)
    rw [two_mul, abs_sub_comm c]
    exact add_le_add x.property.1 y.property.1
  obtain ⟨t, ht, _, he⟩ := (hr.pullback (Subtype.val : E → X)).cover
    (fun x => s x) hδ hη (fun x => by rw [hd]; exact x.property.2) hx
  exact ⟨t, ht, fun _ ⟨x, hx, h⟩ => he ⟨⟨x, hx⟩, h⟩⟩

theorem measure (S : Finset α) (hμ : IntervalBound μ q)
    (c : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    μ (s '' {x | |f S x - c| ≤ δ ∧ η ≤ ‖P.M S x x‖}) ≤
      2 * Jet.cost D S.card * q (8 * δ / η) := by
  obtain ⟨K, hr, hd, hc⟩ := P.bounded_kernel S
  simpa only [hd] using hr.sublevel_measure s (f S) hc hμ c hδ hη

end JetResponse

end Mbl.Probability
