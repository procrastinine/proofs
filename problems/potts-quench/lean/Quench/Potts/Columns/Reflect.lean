module

public import Quench.Potts.Columns.Harmonic

/-!
# Reflection of a ring around its marked site
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Spatial

open MeasureTheory Real Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {β F G : ℝ} {f g : C → ℝ} {n N j : ℕ}

omit [Nonempty C] in
theorem reflected_pair {X : Type*} [Fintype X] [DecidableEq X] (A : Matrix X X ℝ)
    (h : Heat.Gram A) (u v : X → ℝ) (i j : ℕ) :
    Heat.pair A u v i j = Heat.pair A u v j i := by
  unfold Heat.pair
  rw [add_comm i j]
  congr 1
  conv_lhs => rw [← Matrix.trace_transpose]
  simp only [transpose_mul,transpose_pow,h.symmetric,diagonal_transpose]
  rw [← mul_assoc,← mul_assoc,Matrix.trace_mul_comm _ (diagonal u)]
  simp only [mul_assoc]

theorem read_reflect {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (e : ℝ) (f g : C → ℝ)
    (hj : 0 < j) (hN : j < N) :
    read e t u f g (N-j) N = read e t u f g j N := by
  have h₁ := read_limit ht hu e f g (show N-j < N by omega)
  have h₂ := read_limit ht hu e f g hN
  refine tendsto_nhds_unique h₁ (h₂.congr fun k => ?_)
  rw [Nat.sub_sub_self hN.le]
  exact reflected_pair _ (gram C ht hu e k) _ _ _ _

theorem mode_reflect (hβ : 0 ≤ β) (e : ℝ) (f : C → ℝ) (k : ℤ)
    (hj : 0 < j) (hN : j < N) :
    timeMode e β f k (N-j) N = timeMode e β f k j N := by
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hτ
  exact congrArg (fun a : ℝ => harmonic k τ * a)
    (read_reflect (mul_nonneg hβ hτ.1) (mul_nonneg hβ (sub_nonneg.mpr hτ.2)) e f f hj hN)

def ringCoefficient (e β : ℝ) (f : C → ℝ) (p : ℝ) (k : ℤ) (N : ℕ) :=
  ∑ j : Fin N, cos (p*j.val) * (timeMode e β f k j.val N).re

def coefficient (e β : ℝ) (f : C → ℝ) (p : ℝ) (k : ℤ) :=
  ∑' j : ℤ, cos (p*j) * (lineMode e β f k j.natAbs).re

omit [Nonempty C] in
theorem sum_halves {A : Type*} [AddCommMonoid A] (f : ℕ → A) (N : ℕ)
    (h : ∀ j, 0 < j → j < N → f (N-j) = f j) :
    (∑ j ∈ range N, f j) =
      (∑ j ∈ range ((N+1)/2), f j) + ∑ j ∈ range (N/2), f (j+1) := by
  have he := Finset.sum_range_add f ((N+1)/2) (N/2)
  rw [show (N+1)/2 + N/2 = N by omega] at he
  rw [he,← sum_range_reflect (fun j => f ((N+1)/2+j)) (N/2)]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hh := mem_range.mp hj
  rw [show (N+1)/2+(N/2-1-j) = N-(j+1) by omega]
  exact h _ (by omega) (by omega)

theorem split_ring (hβ : 0 ≤ β) (e : ℝ) (f : C → ℝ) {p : ℝ}
    (hp : ∃ l : ℤ, p*N = 2*π*l) (k : ℤ) :
    ringCoefficient e β f p k N =
      (∑ j ∈ range ((N+1)/2), cos (p*j) * (timeMode e β f k j N).re) +
      ∑ j ∈ range (N/2), cos (p*(j+1:ℕ)) * (timeMode e β f k (j+1) N).re := by
  obtain ⟨l,hl⟩ := hp
  let g := fun j : ℕ => cos (p*j) * (timeMode e β f k j N).re
  rw [ringCoefficient,Fin.sum_univ_eq_sum_range g]
  apply sum_halves
  intro j hj hN
  dsimp only [g]
  rw [mode_reflect hβ e f k hj hN,Nat.cast_sub hN.le,mul_sub,hl,mul_comm _ (l:ℝ),
    Real.cos_int_mul_two_pi_sub]

end Quench.Potts.Spatial
end
