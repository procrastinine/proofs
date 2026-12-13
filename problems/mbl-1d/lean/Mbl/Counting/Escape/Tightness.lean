module

public import Mbl.Counting.Escape.Uniform
public import Mathlib.Data.Int.Interval

/-!
# Limiting mass and uniform tightness on the integer line

A long sum of consecutive label vectors tests a finite transfer range
at every time. Its inner rows contain any prescribed finite set of
displacements. In particular, if all the limiting mass is retained
at finite transfers, the instantaneous laws are uniformly tight.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting.Escape

open Finset MeasureTheory Filter Mbl.Limits
open Mbl.LateTime (mean mean_finsetSum)
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {D : Dynamics E} {e : ℤ → E} {p : ℝ → ℤ → ℝ}

/-- The closed integer range of radius r. -/
def band (r : ℕ) := Finset.Icc (-(r : ℤ)) (r : ℤ)

/-- A single finite range captures all but ε of the law simultaneously
at all times. -/
def Tight (p : ℝ → ℤ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℕ, ∀ t : ℝ, 1-ε ≤ event p (band r) t

theorem within_band (F : Finset ℤ) : ∃ k : ℕ, F ⊆ band k := by
  refine ⟨∑ x ∈ F, x.natAbs,?_⟩
  intro x hx
  have h : x.natAbs ≤ ∑ j ∈ F, j.natAbs := single_le_sum (fun _ _ => Nat.zero_le _) hx
  exact mem_Icc.mpr (by omega)

namespace Law

variable (h : Law D e p)

include h

/-- The middle n+1 rows of n+2k+1 consecutive labels each see the
entire finite set F of displacements. -/
theorem uniform_range {F : Finset ℤ} {k : ℕ} (hF : F ⊆ band k) (n : ℕ) (t : ℝ) :
    2*((n : ℝ)+1)*(∑ j ∈ F, g D e j) - (n+2*(k : ℝ)+1) ≤
      (n+2*(k : ℝ)+1) * event p (band (n+2*k)) t := by
  let B := Finset.Icc (0 : ℤ) n
  let S := Finset.Icc (-(k : ℤ)) ((n : ℤ)+k)
  have hb : B ⊆ S := by
    intro j hj
    have := mem_Icc.mp hj
    exact mem_Icc.mpr (by omega)
  have hf : ∀ j ∈ B, ∀ l ∈ F, l+j ∈ S := by
    intro j hj l hl
    have := mem_Icc.mp hj
    have hh := mem_Icc.mp (hF hl)
    exact mem_Icc.mpr (by omega)
  have hw : ∀ i ∈ S, ∀ j ∈ S, i-j ∈ band (n+2*k) := by
    intro i hi j hj
    have h₁ := mem_Icc.mp hi
    have h₂ := mem_Icc.mp hj
    exact mem_Icc.mpr (by omega)
  have hB : B.card = n+1 := by unfold B; rw [Int.card_Icc]; omega
  have hS : S.card = n+2*k+1 := by unfold S; rw [Int.card_Icc]; omega
  have he := h.uniform_bound hb hf hw t
  rw [hB,hS] at he
  push_cast at he
  exact he

/-- Any threshold strictly below twice the retained mass minus one
is met by one sufficiently large finite range at all times. -/
theorem uniform_mass {b : ℝ} (hb : b < 2*mass D e - 1) :
    ∃ r : ℕ, ∀ t : ℝ, b < event p (band r) t := by
  have ht : Tendsto (fun F : Finset ℤ => ∑ j ∈ F, g D e j) atTop (𝓝 (mass D e)) :=
    h.summable.hasSum
  obtain ⟨F,hf⟩ := (ht.eventually_const_lt
    (show (b+1)/2 < mass D e by linarith)).exists
  obtain ⟨k,hk⟩ := within_band F
  have he : 0 < 2*(∑ j ∈ F, g D e j) - (b+1) := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (2*k*(b+1)/(2*(∑ j ∈ F, g D e j)-(b+1)))
  rw [div_lt_iff₀ he] at hn
  refine ⟨n+2*k,fun t => ?_⟩
  apply (mul_lt_mul_iff_right₀ (by positivity : 0 < (n : ℝ)+2*k+1)).mp
  linarith [h.uniform_range hk n t]

/-- Full limiting mass is equivalent to tightness uniformly in time.
The forward implication places no moment condition on the transfers. -/
theorem tight_iff : Tight p ↔ mass D e = 1 := by
  constructor
  · intro ht
    refine le_antisymm h.mass_le_one (le_of_not_gt fun hl => ?_)
    obtain ⟨r,hr⟩ := ht ((1-mass D e)/2) (by linarith)
    have hb := (h.event_lower _ hr).trans (h.sum_le_mass _)
    linarith
  · intro hm ε hε
    obtain ⟨r,hr⟩ := h.uniform_mass (show 1-ε < 2*mass D e-1 by linarith)
    exact ⟨r,fun t => (hr t).le⟩

theorem tight_of_hasSum (hg : HasSum (g D e) 1) : Tight p := h.tight_iff.mpr hg.tsum_eq

end Law

end Mbl.Counting.Escape
