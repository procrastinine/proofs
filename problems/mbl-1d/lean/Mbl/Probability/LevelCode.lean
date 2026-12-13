module

public import Mbl.Probability.Quadratic

/-!
# Finite coefficient sets for sums of one-particle energies

Each coefficient is a subset sum of a fixed list of real weights.
Use one copy of the occupation representation per weight, with the
subset chosen separately at every level. This includes sparse signed
sums and allows binary representations of large integer alphabets.
-/

@[expose] public section
noncomputable section

open Finset Matrix MeasureTheory
open scoped ENNReal

namespace Mbl.Probability.Occupied

open Jet

universe u

variable {I τ α κ : Type*} [Fintype I] [DecidableEq I] [Fintype τ]
    {J : τ → Type u} [∀ a, Fintype (J a)] [∀ a, DecidableEq (J a)]
    (P : ∀ a, SpectralBlock I (J a)) (r : τ → I → ℝ)

/-- An arbitrary real linear combination of levels and a field-linear
shift per block. -/
def combination (b : ∀ a, J a → ℝ) (x : I → ℝ) :=
  ∑ a, ((∑ i, b a i * (P a).levels x i) + scalar (r a) x)

/-- Only levels with nonzero coefficients need be simple. -/
def Regular (b : ∀ a, J a → ℝ) (x : I → ℝ) : Prop :=
  ∀ a i, b a i ≠ 0 → (P a).SimpleAt x i

/-- All choices of subsets are allowed for each level independently. -/
def Expressible (w : κ → ℝ) (z : ℝ) : Prop := ∃ T : Finset κ, ∑ i ∈ T, w i = z

def Admissible (w : κ → ℝ) (b : ∀ a, J a → ℝ) (x : I → ℝ) : Prop :=
  Regular P b x ∧ ∀ a i, Expressible w (b a i)

variable {w : κ → ℝ} {b : ∀ a, J a → ℝ} {x : I → ℝ}

omit [Fintype I] [Fintype τ] in
private lemma expand (h : Admissible P w b x) :
    ∃ U : ∀ a, J a → Finset κ,
      (∀ a i, (∑ j ∈ U a i, w j) = b a i) ∧
      ∀ a i, ∀ j ∈ U a i, (P a).SimpleAt x i := by
  have hs (a : τ) (i : J a) :
      ∃ T : Finset κ, (∑ j ∈ T, w j) = b a i ∧ ∀ _ ∈ T, (P a).SimpleAt x i := by
    by_cases hz : b a i = 0
    · exact ⟨∅, by simp [hz]⟩
    obtain ⟨T,hT⟩ := h.2 a i
    exact ⟨T,hT,fun _ _ => h.1 a i hz⟩
  choose U hU hv using hs
  exact ⟨U,hU,hv⟩

variable [Fintype κ] [DecidableEq κ]

private def rate (w : κ → ℝ) (l : κ) (p : τ × κ) : I → ℝ :=
  fun i => if p.2 = l then (w l)⁻¹ * r p.1 i else 0

private def sector (U : ∀ a, J a → Finset κ) (p : τ × κ) : Finset (J p.1) :=
  univ.filter fun i => p.2 ∈ U p.1 i

private lemma representation {l : κ} (hl : w l ≠ 0) {U : ∀ a, J a → Finset κ}
    (h : ∀ a i, (∑ j ∈ U a i, w j) = b a i) (y : I → ℝ) :
    combination P r b y =
      ∑ p : τ × κ, w p.2 * energy (P p.1) (rate r w l p) y (sector U p) := by
  rw [combination, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  simp only [energy, mul_add, sum_add_distrib]
  congr 1
  · simp only [sector, sum_filter, mul_sum]
    rw [sum_comm (s := univ) (t := univ) (f := fun j i =>
      w j * (if j ∈ U a i then (P a).levels y i else 0))]
    refine sum_congr rfl fun i _ => ?_
    rw [← h]
    simp only [mul_ite, mul_zero, ← sum_filter, filter_mem_eq_inter,
      univ_inter, sum_mul]
  · rw [sum_eq_single_of_mem l (mem_univ _)]
    · simp only [rate, scalar, ite_true, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      field_simp
    · intro j _ hj
      simp [rate, scalar, hj]

variable [Fintype α] [LinearOrder α] {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]
    {q : ℝ → ℝ≥0∞}

/-- Tensor-product dimension for one list of weights per block. -/
def copyDim (J : τ → Type u) [∀ a, Fintype (J a)] (m : ℕ) := 2 ^ (m * ∑ a, Fintype.card (J a))

theorem combination_mixed_measure (hw : ∃ l, w l ≠ 0)
    (d : α → I) (S : Finset α) (hS : S.Nonempty)
    (hμ : ∀ j ∈ S, ConditionalBound μ (d j) q) (c : ℝ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    μ {x | ∃ b, Admissible P w b x ∧ |combination P r b x - c| ≤ δ ∧
      η ≤ |mixed (axes d) (combination P r b) S x|} ≤
      2 * totalCost (copyDim J (Fintype.card κ)) S.card * q (8 * (δ / η) ^ (S.card : ℝ)⁻¹) := by
  obtain ⟨l,hl⟩ := hw
  have hc : copyDim J (Fintype.card κ) = 2 ^ ∑ p : τ × κ, Fintype.card (J p.1) := by
    rw [Fintype.sum_prod_type]
    change copyDim J (Fintype.card κ) = 2 ^ ∑ a, ∑ _ : κ, Fintype.card (J a)
    simp only [copyDim, sum_const, card_univ, smul_eq_mul, mul_sum]
  rw [hc]
  refine (measure_mono ?_).trans (subset_mixed_measure
    (J := fun p : τ × κ => J p.1) (fun p => P p.1) (fun p => w p.2) (rate r w l) d S hS hμ c hδ hη)
  rintro x ⟨b,hb,hg,hr⟩
  obtain ⟨U,hU,hv⟩ := expand P hb
  refine ⟨sector U,fun p i hi => hv p.1 i p.2 (mem_filter.mp hi).2,?_,?_⟩
  · rwa [representation P r hl hU x] at hg
  · rwa [funext (representation P r hl hU)] at hr

/-- The event that one of the frequencies is close to c and has
a large coordinate derivative of order k. -/
def CombinationDetected (w : κ → ℝ) (k : ℕ) (c δ η : ℝ) : Set (I → ℝ) :=
  {x | ∃ d : Fin k → I, ∃ b, Admissible P w b x ∧ |combination P r b x - c| ≤ δ ∧
    η ≤ |mixed (axes d) (combination P r b) univ x|}

theorem combination_order_measure (hw : ∃ l, w l ≠ 0) {k : ℕ} (hk : 0 < k) (hμ : ∀ i, ConditionalBound μ i q)
    (c : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    μ (CombinationDetected P r w k c δ η) ≤ (Fintype.card I : ℝ≥0∞) ^ k *
      (2 * totalCost (copyDim J (Fintype.card κ)) k * q (8 * (δ / η) ^ (k : ℝ)⁻¹)) := by
  let : NeZero k := ⟨hk.ne'⟩
  let W := fun d : Fin k → I => {x | ∃ b, Admissible P w b x ∧ |combination P r b x - c| ≤ δ ∧
    η ≤ |mixed (axes d) (combination P r b) univ x|}
  have hc (d : Fin k → I) : μ (W d) ≤
      2 * totalCost (copyDim J (Fintype.card κ)) k * q (8 * (δ / η) ^ (k : ℝ)⁻¹) := by
    simpa only [W, card_univ, Fintype.card_fin] using combination_mixed_measure P r hw d univ
      univ_nonempty (fun j _ => hμ (d j)) c hδ hη
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le univ W).trans
    ((sum_le_sum (fun d _ => hc d)).trans_eq ?_))
  · rintro x ⟨d,hd⟩
    exact Set.mem_iUnion₂.mpr ⟨d,mem_univ _,hd⟩
  · simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow]

/-- One estimate tests all derivative orders from 1 through k. At energy
resolution η aᵏ the cost of the interval estimate is q(8a), independent
of the sizes of the individual spectral gaps. -/
theorem combination_orders_measure (hw : ∃ l, w l ≠ 0) (k : ℕ) (hμ : ∀ i, ConditionalBound μ i q)
    (c : ℝ) {a η : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hη : 0 < η) :
    μ (⋃ j ∈ Icc 1 k, CombinationDetected P r w j c (η * a ^ k) η) ≤
      (∑ j ∈ Icc 1 k, (Fintype.card I : ℝ≥0∞) ^ j *
        (2 * totalCost (copyDim J (Fintype.card κ)) j)) * q (8 * a) := by
  rw [sum_mul]
  refine (measure_biUnion_finset_le _ _).trans (sum_le_sum fun j hj => ?_)
  obtain ⟨hj',hj''⟩ := mem_Icc.mp hj
  have hle : η * a ^ k ≤ η * a ^ j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha.le ha' hj'') hη.le
  have hc := combination_order_measure P r hw hj' hμ c (by positivity : 0 < η * a ^ j) hη
  rw [mul_div_cancel_left₀ _ hη.ne', Real.pow_rpow_inv_natCast ha.le
    (show j ≠ 0 by omega), ← mul_assoc] at hc
  refine (measure_mono ?_).trans hc
  rintro x ⟨d,b,hb,hg,hr⟩
  exact ⟨d,b,hb,hg.trans hle,hr⟩

end Mbl.Probability.Occupied

