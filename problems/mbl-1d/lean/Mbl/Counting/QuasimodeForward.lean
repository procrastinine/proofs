module

public import Mbl.Counting.QuasimodeUnion

/-!
# The forward inequality for the best basis of quasimodes

Each vector may optimize its own charge interval. We first compare the
mean of these probabilities with the transfer law in an arbitrary
orthonormal basis of approximate energy eigenstates. We then optimize
over bases of definite total charge.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Matrix Finset Mbl.TraceBasis Mbl.Memory
open Mbl.Probability.Packet (size)
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {K I J : Type*} [Fintype K] [DecidableEq K] [Fintype I]
    {P : I → Matrix K K ℂ} {H U : Matrix K K ℂ} {E : K → ℝ} {r T η : ℝ}

/-- Orthonormal basis of approximate energy eigenvectors with definite
total charge Q. Each column can have its own energy and charge. -/
def QuasimodeBasis (H Q U : Matrix K K ℂ) (η : ℝ) : Prop :=
  U ∈ unitary (Matrix K K ℂ) ∧ (∃ c, coords U Q = realDiag c) ∧
    ∃ E : K → ℝ, ∀ i, size (H *ᵥ U.col i - (E i : ℂ) • U.col i) ≤ η

/-- Best mean charge concentration in a basis at energy resolution η. -/
def bestInterval (P : I → Matrix K K ℂ) (m : I → ℝ) (H Q : Matrix K K ℂ)
    (η r : ℝ) := sSup {b : ℝ | ∃ U, QuasimodeBasis H Q U η ∧ b = meanInterval P m U r}

theorem mean_le_best (hp : Projective P) {Q : Matrix K K ℂ}
    (hu : QuasimodeBasis H Q U η) (m : I → ℝ) (r : ℝ) :
    meanInterval P m U r ≤ bestInterval P m H Q η r := by
  refine le_csSup ⟨1, ?_⟩ ⟨U, hu, rfl⟩
  rintro b ⟨V, hV, rfl⟩
  exact meanInterval_le_one hp hV.1 _ _

lemma triangular_inRange_nonneg (P : I → Matrix K K ℂ) (m : I → ℝ) (H : Matrix K K ℂ)
    (r : ℝ) (hT : 0 < T) :
    0 ≤ triangular (fun t => inRange P m H t r) T :=
  (Block.triangular_constant hT 0).ge.trans
    (triangular_mono continuous_const (inRange_continuous _ _ _ _) (fun _ =>
      inRange_nonneg _ _ _ _ _) hT)

variable [Nonempty K]

private theorem quasimode_cover [DecidableEq J]
    (hH : H.IsHermitian) (hp : Projective P) (m : I → ℝ)
    (hU : U ∈ unitary (Matrix K K ℂ)) (hT : 0 < T) (E : K → ℝ)
    (q : I → J) {N : ℕ} (hd : ∀ i j, q i = q j → |m i - m j| ≤ r)
    (hc : ∀ z : ℝ, ∃ S : Finset J, S.card ≤ N ∧
      ∀ j, z ≤ m j ∧ m j ≤ z+r → q j ∈ S) :
    (∑ i, max (intervalPeak P m U i r -
      size (H *ᵥ U.col i - (E i : ℂ) • U.col i) * T / 4) 0 ^ 2) /
        (Fintype.card K : ℝ) ≤ N * triangular (fun t => inRange P m H t r) T := by
  refine quasimode_union hH hp m hU hT E (Set.rangeFactorization q)
    (fun i j he => hd i j (congrArg Subtype.val he)) ?_
  intro z
  obtain ⟨S, hs, hh⟩ := hc z
  refine ⟨univ.filter (fun j : Set.range q => j.val ∈ S), ?_,
    fun j hj => mem_filter.mpr ⟨mem_univ _, hh j hj⟩⟩
  exact le_trans (card_le_card_of_injOn Subtype.val
    (fun _ hj => (mem_filter.mp hj).2) Subtype.val_injective.injOn) hs

/-- The squared positive parts can be summed before averaging. This
allows different residuals at every column, with no spacing hypothesis. -/
theorem quasimode_columns (hH : H.IsHermitian) (hp : Projective P) (m : I → ℝ)
    (hU : U ∈ unitary (Matrix K K ℂ)) (hT : 0 < T) (hr : 0 ≤ r) (E : K → ℝ) :
    (∑ i, max (intervalPeak P m U i r -
      size (H *ᵥ U.col i - (E i : ℂ) • U.col i) * T / 4) 0 ^ 2) / (Fintype.card K : ℝ) ≤
      (if r = 0 then 1 else 2) * triangular (fun t => inRange P m H t r) T := by
  rcases hr.eq_or_lt with h | h
  · subst r
    rw [ite_eq_left rfl, ← Nat.cast_one]
    refine quasimode_cover hH hp m hU hT E m (fun i j hij => by simp [hij]) ?_
    intro z
    refine ⟨{z}, by simp, fun j hj => mem_singleton.mpr ?_⟩
    exact le_antisymm (by simpa using hj.2) hj.1
  · rw [ite_eq_right h.ne', ← Nat.cast_ofNat]
    refine quasimode_cover hH hp m hU hT E (fun i => bin r 0 (m i))
      (fun _ _ hij => bin_width h hij) ?_
    exact fun z => ⟨{bin r 0 z, bin r 0 z + 1}, by simp, fun j hj => bin_cover h 0 z (m j) hj⟩

/-- A test using only the columns in a subset S. The other columns
need satisfy no energy or charge constraints. -/
theorem quasimode_fraction (hH : H.IsHermitian) (hp : Projective P) (m : I → ℝ)
    (hU : U ∈ unitary (Matrix K K ℂ)) (hT : 0 < T) (hr : 0 ≤ r) (S : Finset K) {a : ℝ}
    (he : ∀ i ∈ S, size (H *ᵥ U.col i - (E i : ℂ) • U.col i) ≤ η)
    (hs : ∀ i ∈ S, ∃ z : ℝ, a ≤ intervalProb P m U i r z) :
    (S.card : ℝ) / (Fintype.card K : ℝ) * max (a - η*T/4) 0 ^ 2 ≤
      (if r = 0 then 1 else 2) * triangular (fun t => inRange P m H t r) T := by
  refine le_trans ?_ (quasimode_columns hH hp m hU hT hr E)
  rw [div_mul_eq_mul_div, ← nsmul_eq_mul, ← sum_const]
  refine div_le_div_of_nonneg_right (le_trans ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _))) (by positivity)
  refine sum_le_sum fun i hi => pow_le_pow_left₀ (le_max_right _ _) (max_le_max ?_ le_rfl) _
  obtain ⟨z,hz⟩ := hs i hi
  exact sub_le_sub (hz.trans (intervalProb_le_peak hp hU m i r z))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (he i hi) hT.le) (by norm_num))

/-- Width zero needs only one bin. At positive width two bins suffice,
regardless of the spacing or multiplicities of the charge readings. -/
theorem quasimode_interval (hH : H.IsHermitian) (hp : Projective P) (m : I → ℝ)
    (hU : U ∈ unitary (Matrix K K ℂ)) (hT : 0 < T) (hr : 0 ≤ r)
    (he : ∀ i, size (H *ᵥ U.col i - (E i : ℂ) • U.col i) ≤ η) :
    meanInterval P m U r ≤ η * T / 4 +
      Real.sqrt ((if r = 0 then 1 else 2) * triangular (fun t => inRange P m H t r) T) := by
  rw [← sub_le_iff_le_add', meanInterval]
  refine le_trans ?_ (quasimode_average_bound _ (quasimode_columns hH hp m hU hT hr E))
  have hh : η * T / 4 = (∑ _i : K, η*T/4) / (Fintype.card K : ℝ) := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    field_simp
  rw [hh, ← sub_div, ← Finset.sum_sub_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => le_trans ?_ (le_max_left _ _))
    (by positivity)
  exact sub_le_sub le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (he i) hT.le) (by norm_num))

/-- The probability of a transfer of magnitude at most r controls the
best concentration over all admissible bases, at every positive time
resolution T. No assumption on the level spacings is used. -/
theorem quasimode_forward (hH : H.IsHermitian) (hp : Projective P) (m : I → ℝ)
    (Q : Matrix K K ℂ) (hT : 0 < T) (hr : 0 ≤ r) (hη : 0 ≤ η) :
    max (bestInterval P m H Q η r - η * T / 4) 0 ^ 2 ≤
      (if r = 0 then 1 else 2) * triangular (fun t => inRange P m H t r) T := by
  have hc : (0:ℝ) < (if r = 0 then 1 else 2) := by split <;> norm_num
  rw [← Real.le_sqrt (le_max_right _ _)
    (mul_nonneg hc.le (triangular_inRange_nonneg _ _ _ _ hT)), max_le_iff, sub_le_iff_le_add']
  refine ⟨Real.sSup_le ?_ (by positivity), Real.sqrt_nonneg _⟩
  rintro b ⟨V, ⟨hV, _, E, he⟩, rfl⟩
  exact quasimode_interval hH hp m hV hT hr he

end Mbl.Counting
