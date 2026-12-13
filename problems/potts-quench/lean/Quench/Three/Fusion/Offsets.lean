module

public import Quench.Three.Fusion.Sum

/-!
# Charge sectors and the possible chiral offsets

Once the scaled rate and momentum converge, compactness permits a
choice of plateau on a finer filter. The scalar invariant determines
their sum modulo four pi on that filter and hence at the original
limit.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Complex Contour Inversion Quench.Potts.Three.Spectral.Frame

variable {ι : Type*} {β : Bulk ell} {l : Filter ι} {N : ι → ℕ}
  {L : ∀ i, Level (N i)} {r p a b : ℝ} {s : Prop}

/-- Allowed fractional parts for one chiral energy in a fixed sector.
The proposition s means that the colour charge is trivial. -/
def Offset (s : Prop) (a : ℝ) :=
  (s ∧ (a = 0 ∨ a = 2/5)) ∨ (¬s ∧ (a = 1/15 ∨ a = 2/3))

theorem offset_bounds (ha : Offset s a) : 0 ≤ a ∧ a ≤ 2/3 := by
  rcases ha with ⟨_,rfl|rfl⟩ | ⟨_,rfl|rfl⟩ <;> norm_num

theorem offset_charged (ha : Offset s a) (hs : ¬s) : 1/15 ≤ a := by
  rcases ha with ⟨h,_⟩ | ⟨_,rfl|rfl⟩
  · contradiction
  all_goals norm_num

theorem real_residue (he : res (-((a:ℂ)*(Real.pi:ℂ)^2)) =
    res (-((b:ℂ)*(Real.pi:ℂ)^2) + -(Real.pi:ℂ)*(r+p))) :
    ∃ j : ℤ, r+p = Real.pi*(a-b+4*j) := by
  obtain ⟨k,hk⟩ := res_eq.mp he
  rw [period_sq] at hk
  refine ⟨-k,ofReal_injective ?_⟩
  push_cast
  apply mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero)
  linear_combination hk

theorem Scaling.mono (h : Scaling β l L r p) {l' : Filter ι} (hl : l' ≤ l) :
    Scaling β l' L r p :=
  ⟨h.wide,h.large.mono_left hl,h.rate.mono_left hl,
    h.momentum.mono_left hl⟩

theorem Scaling.offset [l.NeBot] (h : Scaling β l L r p) (hq : β.Quadratic)
    (hs : ∀ᶠ i in l, (L i).Neutral ↔ s) :
    ∃ a : ℝ, Offset s a ∧ ∃ j : ℤ, r+p+2*Real.pi/15 = 4*Real.pi*(a+j) := by
  classical
  let f := Ultrafilter.of l
  have hf : (f : Filter ι) ≤ l := Ultrafilter.of_le _
  obtain ⟨Y,hY⟩ := h.regime
  obtain ⟨c,hc,u⟩ := hY.ultralimit f hf
  have he : ∀ᶠ i in f, endNumber (L i) =
      if s then -5*(Real.pi:ℂ)^2/3 else -(Real.pi:ℂ)^2/3 := by
    filter_upwards [hs.filter_mono hf] with i hi
    simp only [endNumber_eq,hi]
  have hu := u.sum_rule (h.mono hf) hq he
  have aux (a b : ℝ) (e : res (-((a:ℂ)*(Real.pi:ℂ)^2)) =
      res (-((b:ℂ)*(Real.pi:ℂ)^2) + -(Real.pi:ℂ)*(r+p))) :
      ∃ j : ℤ, r+p = Real.pi*(a-b+4*j) := real_residue e
  by_cases hn : s
  · rw [ite_eq_left hn] at hu
    rcases golden_values hc with rfl|rfl
    · rw [positive_plateau] at hu
      obtain ⟨j,hj⟩ := aux (5/3) (9/5) (by push_cast; convert hu using 2 <;> ring)
      exact ⟨0,.inl ⟨hn,.inl rfl⟩,j,by rw [hj];ring⟩
    rw [negative_plateau] at hu
    obtain ⟨j,hj⟩ := aux (5/3) (1/5) (by push_cast; convert hu using 2 <;> ring)
    exact ⟨2/5,.inl ⟨hn,.inr rfl⟩,j,by rw [hj];ring⟩
  rw [ite_eq_right hn] at hu
  rcases golden_values hc with rfl|rfl
  · rw [positive_plateau] at hu
    obtain ⟨j,hj⟩ := aux (1/3) (9/5) (by push_cast; convert hu using 2 <;> ring)
    exact ⟨2/3,.inr ⟨hn,.inr rfl⟩,j-1,by rw [hj];push_cast;ring⟩
  rw [negative_plateau] at hu
  obtain ⟨j,hj⟩ := aux (1/3) (1/5) (by push_cast; convert hu using 2 <;> ring)
  exact ⟨1/15,.inr ⟨hn,.inl rfl⟩,j,by rw [hj];ring⟩

end Quench.Potts.Three.Spectral
end
