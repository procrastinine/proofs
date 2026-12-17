import Kpz.ThermalVertex.Transition
import Kpz.ThermalVertex.Rational

/-!
# Positive sector transitions at almost every rapidity

One nonzero projected matrix gives a witness to positivity of a
sector transition. The witness can vanish only finitely often along
a rational family of unitary gates. There are only finitely many
transitions for a fixed register.
-/

noncomputable section
open Matrix Finset Filter Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Kronecker

namespace Kpz.ThermalVertex

variable {N d : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α]
  {T : Fin N → Matrix α α ℂ} (Sec : LaxData.Sectors T)

theorem transition_pos (R : Gate α d) (i j : Fin (Sec.k+1)) :
    0 < LaxData.pjl R.R (Sec.P i) (Sec.P j) ↔
    ∃ a b, liftLin (Sec.P j) (R.Rᴴ * (Sec.P i (Matrix.single a b 1) ⊗ₖ 1) * R.R) ≠ 0 := by
  constructor
  · intro h
    by_contra! h'
    simp only [LaxData.pjl,← liftLin_apply,h',conjTranspose_zero,
      trace_zero,Complex.zero_re,sum_const_zero,mul_zero,lt_self_iff_false] at h
  rintro ⟨a,b,hab⟩
  have hp := lt_of_le_of_ne (Nat.cast_nonneg _ : 0 ≤
    (Module.finrank ℂ (LinearMap.range (Sec.P i)):ℝ)) (Sec.finrank_ne_zero i).symm
  unfold LaxData.pjl
  simp only [← hn_sq,← liftLin_apply]
  refine mul_pos (by positivity) (sum_pos' (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    ⟨a,mem_univ _,sum_pos' (fun _ _ => sq_nonneg _) ⟨b,mem_univ _,?_⟩⟩)
  exact sq_pos_of_ne_zero (fun hx => hab (hn_eq_zero hx))

variable {R : ℝ → Gate α d}

theorem transitions (L : LiftGate (fun u => (R u).R)) (u : ℝ) :
    ∀ᶠ x : ℝ in cofinite, ∀ i j, 0 < LaxData.pjl (R u).R (Sec.P i) (Sec.P j) →
      0 < LaxData.pjl (R x).R (Sec.P i) (Sec.P j) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : 0 < LaxData.pjl (R u).R (Sec.P i) (Sec.P j)
  · obtain ⟨a,b,hab⟩ := (transition_pos Sec _ _ _).mp h
    filter_upwards [projected_nonzero L _ _ hab] with x hx
    exact fun _ => (transition_pos Sec _ _ _).mpr ⟨a,b,hx⟩
  exact Eventually.of_forall fun _ hi => (h hi).elim

variable [Nonempty α] {D : Fin N → Matrix (Fin d) (Fin d) ℂ}

/-- At all but finitely many rapidities a supersolution at u gives
tracial absorption. The resulting rate can depend on the rapidity. -/
theorem rational_absorption (L : LiftGate (fun u => (R u).R)) (u : ℝ)
    (hR : ∀ x b, (R x).R * (T b ⊗ₖ 1 + 1 ⊗ₖ D b) =
      (T b ⊗ₖ 1 + 1 ⊗ₖ D b) * (R x).R)
    (m : Fin (Sec.k+1) → ℝ) (hz : m 0 = 0) (hm : ∀ i, 0 ≤ m i)
    (hs : ∀ i, i ≠ 0 → 1 + ∑ j, LaxData.pjl (R u).R (Sec.P i) (Sec.P j) * m j ≤ m i) :
    ∀ᶠ x : ℝ in cofinite, ∃ M : ℝ, 0 < M ∧
      (R x).Absorbs (Real.sqrt 2) (Real.log 2 / 2) M := by
  filter_upwards [transitions Sec L u] with x hx
  obtain ⟨C,n,hC,hn,hn',hs',hb⟩ := supersolution
    (fun i j => pjl_nonneg _ _ _) (pjl_row_one Sec _ (R u).unit_right) hz hm hs
    (fun i j => pjl_nonneg _ _ _) (pjl_row_one Sec _ (R x).unit_right) hx
  exact ⟨2*C+1,by positivity,absorbs_of_supersolution Sec (R x) (hR x) n hn hn' hs' hb⟩

end Kpz.ThermalVertex
