module

public import Mbl.Heisenberg.Current
public import Mbl.Heisenberg.Disorder
public import Mbl.Intervals.Trials

/-!
# Searching for an insulating interval in an independent field

A trial uses a specified finite set of fields, and good trials provide
an observable for all choices of the outer boundaries. Lengths may be
restricted to a finite range for estimates at bounded times.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open MeasureTheory Finset Filter Mbl.Intervals Mbl.Probability.Front Mbl.Limits.CutScale
open scoped Topology Function

/-- Success is tested using only the fields of a finite interval. The
same event works for all open boundaries outside that interval. -/
def BlockEstimate (W : ℝ) (l : ℕ) (p ε : ℝ) : Prop :=
  ∀ x : ℤ, ∃ G : Set (ℤ → ℝ),
    MeasurableSet[localSpace field (↑(Finset.Ioc x (x+l)) : Set ℤ)] G ∧
    LocalLower field disorder ↑(Finset.Ioc x (x+l)) G p ∧
    ∀ ω ∈ G, ∀ Λ : Finset ℤ, Finset.Ioc x (x+l) ⊆ Λ → Insulating Λ W ω x l ε

/-- The exponential error before weighting is exp(−(g+1)l). -/
def IntervalBounds (W b g C : ℝ) (l₀ : ℕ) : Prop :=
  ∀ l : ℕ, l₀ ≤ l → BlockEstimate W l (Real.exp (-b*l))
    (C * Real.exp (-(g+1)*l))

theorem BlockEstimate.mono {W p ε p' ε' : ℝ} {l : ℕ} (h : BlockEstimate W l p ε)
    (hp : p' ≤ p) (he : ε ≤ ε') : BlockEstimate W l p' ε' := by
  intro x
  obtain ⟨G,hm,hl,hG⟩ := h x
  exact ⟨G,hm,hl.mono hp,fun ω hω Λ hΛ => (hG ω hω Λ hΛ).mono he⟩

/-- A scalar bound uniform over starting points and interval lengths. -/
def tailConstant : ℝ := Real.exp 2 * (1 - Real.exp (-1))⁻¹

theorem tailConstant_pos : 0 < tailConstant := by
  have : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  unfold tailConstant
  positivity

def TailBound (Y : (ℤ → ℝ) → ℕ) : Prop :=
  Measurable Y ∧ ∀ u : ℝ, 1 ≤ u →
    disorder.real {ω | u < (Y ω : ℝ)} ≤ tailConstant * Real.exp (-u)

variable {W b g C : ℝ} {l₀ : ℕ}

/-- The same random bound works at every length, with a constant
independent of the grid and of the starting position. -/
theorem search_intervals {P : ℕ → Prop} (hb : 0 < b) (hl : 0 < l₀)
    {ε : ℕ → ℝ} (h : ∀ l : ℕ, l₀ ≤ l → P l →
      BlockEstimate W l (Real.exp (-b*l)) (ε l))
    (f : ℕ → ℕ → ℤ)
    (hd : ∀ l, l₀ ≤ l → Pairwise (Disjoint on
      (fun j => (↑(Finset.Ioc (f l j) (f l j + l)) : Set ℤ)))) :
    ∃ Y : (ℤ → ℝ) → ℕ, TailBound Y ∧
      ∀ᵐ ω ∂disorder, ∀ l : ℕ, l₀ ≤ l → P l →
        ∃ j : ℕ, (j+1 : ℝ) * l ≤ (Y ω : ℝ) * (l : ℝ)^2 * Real.exp (b*l) ∧
          ∀ Λ : Finset ℤ, Finset.Ioc (f l j) (f l j + l) ⊆ Λ →
            Insulating Λ W ω (f l j) l (ε l) := by
  classical
  let S := fun (l j : ℕ) => (↑(Finset.Ioc (f l j) (f l j + l)) : Set ℤ)
  have ht (l j : ℕ) : ∃ G : Set (ℤ → ℝ),
      MeasurableSet[localSpace field (S l j)] G ∧
      LocalLower field disorder (S l j) G (Real.exp (-b*l)) ∧
      (l₀ ≤ l → P l → ∀ ω ∈ G, ∀ Λ : Finset ℤ, Finset.Ioc (f l j) (f l j + l) ⊆ Λ →
        Insulating Λ W ω (f l j) l (ε l)) := by
    by_cases hv : l₀ ≤ l ∧ P l
    · obtain ⟨G,hG,hp,ha⟩ := h l hv.1 hv.2 (f l j)
      exact ⟨G,hG,hp,fun _ _ => ha⟩
    · refine ⟨Set.univ,MeasurableSet.univ,?_,fun hl hp => (hv ⟨hl,hp⟩).elim⟩
      intro B _
      rw [Set.univ_inter]
      exact mul_le_of_le_one_left measureReal_nonneg (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (by positivity)))
  choose E hm hp he using ht
  have hmf (l j) : MeasurableSet (E l j) := localSpace_le field_le (S l j) _ (hm l j)
  have hf (l) (hl : l₀ ≤ l) (j : ℕ) :
      disorder.real (miss E l (j+1)) ≤ (1-Real.exp (-b*l)) * disorder.real (miss E l j) :=
    miss_step field_le (hm l) (hd l hl) (hp l) j
  have hL : 0 < (1 - Real.exp (-1))⁻¹ := inv_pos.mpr
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  obtain ⟨Y,hY,htail,hs⟩ := budget_with_tail (P := disorder) (B := fun n => bad E b l₀ n)
    (fun n => measurable_bad hmf b l₀ n) hL
    (fun n hn => bad_bound hb (show 1 ≤ (n : ℝ) by exact_mod_cast hn) hf)
  refine ⟨Y,⟨hY,htail⟩,?_⟩
  filter_upwards [hs] with ω hω
  intro l hl' hpl
  obtain ⟨j,hj,hj'⟩ := search_success hl (Nat.cast_nonneg _) hω.2 l hl'
  exact ⟨j,hj',he l j hl' hpl ω hj⟩

theorem grid_disjoint (x : ℤ) (l : ℕ) :
    Pairwise (Disjoint on (fun j : ℕ =>
      (↑(Finset.Ioc (x + j*l) (x + j*l + l)) : Set ℤ))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro k hi hj
  simp only [mem_coe,mem_Ioc] at hi hj
  rcases lt_or_gt_of_ne hij with he | he
  · have h : (i : ℤ) + 1 ≤ j := by omega
    have hh := mul_le_mul_of_nonneg_right h (Int.natCast_nonneg l)
    rw [add_mul,one_mul] at hh
    omega
  · have h : (j : ℤ) + 1 ≤ i := by omega
    have hh := mul_le_mul_of_nonneg_right h (Int.natCast_nonneg l)
    rw [add_mul,one_mul] at hh
    omega

theorem grid_disjoint_left (x : ℤ) (l : ℕ) :
    Pairwise (Disjoint on (fun j : ℕ =>
      (↑(Finset.Ioc (x - (j+1 : ℤ)*l) (x - (j+1 : ℤ)*l + l)) : Set ℤ))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro k hi hj
  simp only [mem_coe,mem_Ioc,add_mul,one_mul] at hi hj
  rcases lt_or_gt_of_ne hij with he | he
  · have h : (i : ℤ) + 1 ≤ j := by omega
    have hh := mul_le_mul_of_nonneg_right h (Int.natCast_nonneg l)
    rw [add_mul,one_mul] at hh
    omega
  · have h : (j : ℤ) + 1 ≤ i := by omega
    have hh := mul_le_mul_of_nonneg_right h (Int.natCast_nonneg l)
    rw [add_mul,one_mul] at hh
    omega

/-- On an interval ending before the first success, use the exactly
conserved total charge instead. -/
theorem search_right {P : ℕ → Prop} (hb : 0 < b) (hl : 0 < l₀)
    {ε : ℕ → ℝ} (he : ∀ l : ℕ, l₀ ≤ l → P l → 0 ≤ ε l)
    (h : ∀ l : ℕ, l₀ ≤ l → P l →
      BlockEstimate W l (Real.exp (-b*l)) (ε l * Real.exp (-(l : ℝ)))) (x : ℤ) :
    ∃ Y : (ℤ → ℝ) → ℕ, TailBound Y ∧
      ∀ᵐ ω ∂disorder, ∀ l : ℕ, l₀ ≤ l → P l →
        ∀ a d : ℤ, x ∈ Finset.Icc a d →
        NearCut (Finset.Icc a d) W ω x ((Y ω : ℝ) * (l : ℝ)^2 * Real.exp (b*l)) (ε l) := by
  obtain ⟨Y,ht,hs⟩ := search_intervals hb hl h (fun l j => x + j*l)
    (fun l _ => grid_disjoint x l)
  refine ⟨Y,ht,?_⟩
  filter_upwards [hs] with ω hω
  intro l hl' hp a d hx
  obtain ⟨j,hj,hG⟩ := hω l hl' hp
  refine nearCut_of_interval (y := x + j*l) (l := l) ?_ ?_ (he l hl' hp) hx (hG _)
  · exact le_add_of_nonneg_right (by positivity)
  · push_cast
    linarith

end Mbl.Heisenberg
