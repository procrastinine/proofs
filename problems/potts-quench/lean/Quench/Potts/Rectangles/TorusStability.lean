module

public import Quench.Potts.Rectangles.TorusCount

/-!
# Eventual constancy of the number of low levels, without an assumed scaling spectrum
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

namespace Isolated

variable (I : Isolated C P x₀ x₁ b)
include D I

theorem no_increase (hh : BoundedHeat C l) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ (S : RowSpectrum C n) (T : RowSpectrum C (n+2)),
      T.lowCount P b ≤ S.lowCount P b := by
  obtain ⟨r,hr,h⟩ := ((eventually_gt_atTop 0).and
    (I.large_time D hh (ε := 1/4) (by norm_num))).exists
  have h₁ := D.step_small hh hr (show 0 < 1/(4*exp (r*x₁)) by positivity)
  filter_upwards [h,(tendsto_add_atTop_nat 2).eventually h,h₁,
    (tendsto_add_atTop_nat 1).eventually h₁] with n hn hm hu hv
  intro he S T
  have hs := (abs_le.mp (hn he S)).2
  have ht := (abs_le.mp (hm (he.add (by decide : Even 2)) T)).1
  rw [lt_div_iff₀ (by positivity)] at hu hv
  by_contra h'
  have hlt : (S.lowCount P b:ℝ) + 1 ≤ T.lowCount P b := by
    exact_mod_cast (show S.lowCount P b + 1 ≤ T.lowCount P b by omega)
  linarith

theorem stable (hh : BoundedHeat C l) :
    ∃ m : ℕ, ∀ᶠ n : ℕ in atTop, Even n → ∀ S : RowSpectrum C n, S.lowCount P b = m := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp (I.no_increase D hh)
  have ht : ∃ m : ℕ, ∃ n : ℕ, N ≤ n ∧ Even n ∧ ∃ S : RowSpectrum C n, S.lowCount P b = m := by
    obtain ⟨S⟩ := row_spectrum C (2*N)
    exact ⟨_,2*N,by omega,even_two_mul _,S,rfl⟩
  obtain ⟨n,hn,he,S,hs⟩ := Nat.find_spec ht
  have h (k : ℕ) : ∃ T : RowSpectrum C (n+2*k), T.lowCount P b ≤ Nat.find ht := by
    induction k with
    | zero =>
      exact ⟨S,hs.le⟩
    | succ k ih =>
      rw [Nat.mul_succ,← add_assoc]
      obtain ⟨T,hT⟩ := ih
      obtain ⟨U⟩ := row_spectrum C (n+2*k+2)
      exact ⟨U,(hN _ (by omega) (he.add (even_two_mul k)) T U).trans hT⟩
  refine ⟨Nat.find ht,?_⟩
  filter_upwards [eventually_ge_atTop (n+2)] with j hj
  intro hj' U
  have hU : Nat.find ht ≤ U.lowCount P b := Nat.find_min' ht ⟨j,by omega,hj',U,rfl⟩
  obtain ⟨k,rfl⟩ : ∃ k, j = n+2*k+2 := by
    rw [Nat.even_iff] at he hj'
    exact ⟨(j-n-2)/2,by omega⟩
  obtain ⟨T,hT⟩ := h k
  exact le_antisymm ((hN _ (by omega) (he.add (even_two_mul k)) T U).trans hT) hU

end Isolated

end Quench.Potts
end
