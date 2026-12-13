module

public import Quench.Potts.RowTraceBounds

/-!
# Uniform control of the lattice torus from a lower bound on the first excited energy
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

open TraceBound

variable {Y d g : ℝ} {N : ℕ}

/-- Energies are measured from the extensive bulk energy. The strictly
positive margin is required only for states above the ground state. -/
def Separated (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (P : Bulk l) (d : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n → ∀ L : RowLine C (finRotate n),
    0 < L.gap (ringVacuum C n) l → 2*d ≤ n*L.rate P

/-- A common interval of angles and one constant for all aspect ratios. -/
structure TorusBound (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (P : Bulk l) where
  height : ℝ
  growth : ℝ
  bound : ℝ
  positive : 0 < height
  nonneg : 0 ≤ growth
  bound_pos : 0 < bound
  estimate : ∀ {n m : ℕ}, 0 < n → 0 < m → Even n → Even m →
    ∀ z : ℂ, z.re = 1/2 → |z.im| ≤ height →
      rectangleTrace C P n m z ≤ exp (growth*m/n + growth*n/m) * bound

include D in
theorem Calibrated.torus (hd : 0 < d) (hd' : d ≤ 1) (hs : Separated C P d) :
    Nonempty (TorusBound C P) := by
  obtain ⟨Y,hy,h⟩ := D.oblique_decay hd hd'
  obtain ⟨N,hN⟩ := eventually_atTop.1 (((eventually_gt_atTop 0).and h).and hs)
  let g := penalty C * exp (π*Y)
  have hp : 0 < d/4 := by positivity
  refine ⟨⟨Y,g,uniform (q C) g (d/4) N,hy,
    mul_nonneg (penalty_nonneg C) (exp_pos _).le,uniform_pos Inversion.one_le_q hp g N,?_⟩⟩
  intro n m hn hm hen hem z hz hb
  have he : excitedBound C P z (d/4) N := by
    intro k hk he L hl
    exact (hN k hk).1.2 L ((hN k hk).2 he L hl) z hz hb
  have hg : penalty C * exp (π*|z.im|) ≤ g :=
    mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_left hb pi_pos.le))
      (penalty_nonneg C)
  exact (D.bounds (hN N le_rfl).1.1 hp hz hg he).aspect hn hm hen hem

/-- Choose a positive even height in a prescribed interval of aspect ratios. -/
theorem even_height {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, 0 < m ∧ Even m ∧ a*n ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*a*n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2/a))] with n hn
  have h : 2 ≤ a*n := by rw [mul_comm]; exact (div_le_iff₀ ha).mp hn
  have hu := Nat.floor_le (show 0 ≤ a*n by positivity)
  have hv := Nat.lt_floor_add_one (a*n)
  refine ⟨2 * ⌊a*n⌋₊,?_,even_two_mul _,?_,?_⟩
  · have : (0:ℝ) < (⌊a*n⌋₊ : ℝ) := by linarith
    exact Nat.mul_pos (by decide) (by exact_mod_cast this)
  all_goals push_cast; linarith

end Quench.Potts
end
