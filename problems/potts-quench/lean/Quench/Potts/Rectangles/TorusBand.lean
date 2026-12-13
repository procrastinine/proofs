module

public import Quench.Potts.Rectangles.TorusStep

/-!
# Counting the first isolated band by a weighted heat trace
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

variable {a b t u : ℝ}

variable (S : RowSpectrum C n) {x₀ x₁ b₀ : ℝ}

/-- An isolated first energy in the limit. Values are measured from the
bulk energy, with scale n divided by the microscopic propagation speed.
The continuum of higher levels is unrestricted above the threshold. -/
structure Isolated (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] (P : Bulk l)
    (x₀ x₁ b : ℝ) : Prop where
  separated : x₁ < b
  ground : Tendsto (fun n : ℕ => n * (ringVacuum C n).line.rate P) atTop (𝓝 x₀)
  level : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Even n →
    ∀ L : RowLine C (finRotate n), 0 < L.gap (ringVacuum C n) l →
      n*L.rate P < b → |n*L.rate P - x₁| ≤ ε

namespace RowSpectrum

def scaled (P : Bulk l) (i : Fin n → C) := n*(S.line i).rate P

def lowCount (P : Bulk l) (b : ℝ) :=
  #{i | 0 < (S.line i).gap (ringVacuum C n) l ∧ S.scaled P i < b}

/-- Scalar reference value on the ground state, first band and complement. -/
def compareAt (P : Bulk l) (b u v : ℝ) (i : Fin n → C) : ℝ :=
  if 0 < (S.line i).gap (ringVacuum C n) l then
    if S.scaled P i < b then v else 0
  else u

include D in
theorem compare_sum (b u v : ℝ) :
    (∑ i, S.compareAt P b u v i) = u + S.lowCount P b * v := by
  let w (i : Fin n → C) := (S.line i).gap (ringVacuum C n) l
  have h (i : Fin n → C) : S.compareAt P b u v i =
      (if 0 < w i then 0 else 1) * u +
      if 0 < w i ∧ S.scaled P i < b then v else 0 := by
    unfold w
    by_cases hi : 0 < (S.line i).gap (ringVacuum C n) l <;> simp [compareAt,hi]
  simp_rw [h]
  rw [sum_add_distrib,← sum_mul,S.ground_count (ringVacuum C n) D.ang D.acute,one_mul,
    ← sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem scaled_ground {i : Fin n → C} (P : Bulk l) (hl : 0 ≤ l) (hl' : l < π/2)
    (hi : ¬ 0 < (S.line i).gap (ringVacuum C n) l) :
    S.scaled P i = n*(ringVacuum C n).line.rate P := by
  have h := le_antisymm (not_lt.mp hi) ((S.line i).gap_nonneg (ringVacuum C n) hl hl')
  rw [(S.line i).gap_eq _ P,sub_eq_zero] at h
  exact congrArg (fun x : ℝ => n*x) h

end RowSpectrum

namespace Isolated

variable (I : Isolated C P x₀ x₁ b) {f : ℝ → ℝ}

include D I in
theorem compare (h : Continuous f) {u v : ℝ} (h₀ : u < f x₀) (h₁ : v < f x₁)
    (ht : ∀ x : ℝ, b ≤ x → 0 ≤ f x) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ S : RowSpectrum C n,
      u + S.lowCount P b * v ≤ ∑ i, f (S.scaled P i) := by
  obtain ⟨ε,hε,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (h.continuousAt.preimage_mem_nhds (lt_mem_nhds h₁))
  filter_upwards [(h.continuousAt.tendsto.comp I.ground).eventually (lt_mem_nhds h₀),
    I.level ε hε] with n hn hi
  intro hn' S
  rw [← S.compare_sum D]
  refine sum_le_sum fun i _ => ?_
  unfold RowSpectrum.compareAt
  split
  · rename_i hL
    split
    · rename_i hb
      exact le_of_lt (he (show S.scaled P i ∈ Metric.closedBall x₁ ε by
        rw [Metric.mem_closedBall,Real.dist_eq];exact hi hn' _ hL hb))
    · rename_i hb
      exact ht _ (not_lt.mp hb)
  rename_i hL
  rw [S.scaled_ground P D.ang D.acute hL]
  exact le_of_lt hn

end Isolated

end Quench.Potts
end
