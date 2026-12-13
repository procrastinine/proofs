import Kpz.Profile.ScatterLastTransfer

/-!
# A gap in the shifted contents of an equal rectangular pair

Testing a highest vector of the pair against the highest vector in
the first register leaves a functional on the second. Ordinary
occupation bounds exclude zero shifted content except at the first
color outside the rectangle. At that color the last nonzero transfer
and the dominance inequality give the missing unit of separation.
-/

noncomputable section

open Matrix

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d a s : ℕ}

structure Leading (R : RectangleModule ι d a s) (F : (ι → ℂ) →ₗ[ℂ] ℂ)
    (w : Fin d → ℝ) : Prop where
  nonzero : F ≠ 0
  weight : ∀ i v (r : ℝ), F v ≠ 0 → R.X i i *ᵥ v = (r : ℂ) • v → w i = level a s i + r
  kill : ∀ i j : Fin d, i < j → j.val < a → ∀ v, F (R.X i j *ᵥ v) = 0

namespace Leading

variable {R : RectangleModule ι d a s} {F : (ι → ℂ) →ₗ[ℂ] ℂ} {w : Fin d → ℝ}
  (h : Leading R F w) (ha : a < d)

include h ha

lemma range (i : Fin d) : level a s i ≤ w i ∧ w i ≤ level a s i + s := by
  obtain ⟨L,hL⟩ := R.creation_test h.nonzero
  obtain ⟨r,hr⟩ := R.create_eigen i L
  have hv : R.create L ≠ 0 := fun hv => hL (by rw [hv, map_zero])
  rw [h.weight i _ r hL hr]
  exact ⟨le_add_of_nonneg_right (R.occupation_lower ha i hv hr),
    add_le_add_right (R.occupation_upper ha.le i hv hr) _⟩

lemma corner (ha₀ : 1 ≤ a) {p : Fin d} (hp : p.val = a) :
    ∃ (k : Fin d) (m : ℕ), k < p ∧ w p = m ∧ w k ≤ 2 * s - (m : ℝ) := by
  let k : Fin d := ⟨a - 1, by omega⟩
  have hk : k.val < a := by simp [k]; omega
  let e : Transfer d a := ⟨k, p, hk, hp.ge⟩
  obtain ⟨m,hm,hz⟩ := R.last_transfer e F ha h.nonzero
  have h₀ (l : Fin d) (hl : l.val < a) (v : ι → ℂ) :
      R.after e F m (R.X l p *ᵥ v) = 0 := by
    rcases eq_or_ne l k with he | he
    · subst l
      change R.after e F m (R.step e *ᵥ v) = 0
      rw [← R.after_next, hz, LinearMap.zero_apply]
    have hlt : l < k := by
      change l.val < a - 1
      have hne : l.val ≠ a - 1 := fun h' => he (Fin.ext h')
      omega
    exact R.last_kill e F hz l hl (h.kill l k hlt hk) v
  obtain ⟨L,hL⟩ := R.creation_test hm
  have hv : R.create L ≠ 0 := fun hv => hL (by rw [hv, map_zero])
  have h₁ := R.occupation_zero p hp.ge h₀ hL
  obtain ⟨r,hr⟩ := R.create_eigen k L
  have h₂ : R.X e.dst e.dst *ᵥ R.create L = ((0 : ℝ) : ℂ) • R.create L := by
    rw [Complex.ofReal_zero, zero_smul]
    exact h₁
  have hw := h.weight e.dst _ _ hL (R.power_eigen e e.dst h₂ m)
  have hu := h.weight e.src _ _ hL (R.power_eigen e e.src hr m)
  rw [target_change] at hw
  rw [source_change] at hu
  have hp' : ¬ p.val < a := not_lt.mpr hp.ge
  simp only [e, level, ite_eq_right hp', ite_eq_left hk, zero_add, mul_one] at hw hu
  exact ⟨k, m, show k.val < p.val by omega, hw, by linarith [R.occupation_upper ha.le k hv hr]⟩

theorem gap (ha₀ : 1 ≤ a) (p : Fin d) (hadd : ∀ k : Fin d, k < p → w p + 1 ≤ w k) :
    1 ≤ |w p - p.val - (s - (a : ℝ))| := by
  rcases lt_trichotomy p.val a with hp | hp | hp
  · have hs := (h.range ha p).1
    rw [level, ite_eq_left hp] at hs
    have hi : (p.val : ℝ) + 1 ≤ a := by exact_mod_cast hp
    exact le_trans (by linarith) (le_abs_self _)
  · obtain ⟨k, m, hk, hm, hu⟩ := h.corner ha ha₀ hp
    have hlt : (m : ℝ) < s := by linarith [hadd k hk]
    have hle : (m : ℝ) + 1 ≤ s := by exact_mod_cast (show m < s by exact_mod_cast hlt)
    rw [hp]
    exact le_trans (by linarith) (neg_le_abs _)
  have hs := (h.range ha p).2
  rw [level, ite_eq_right (not_lt.mpr hp.le)] at hs
  have hi : (a : ℝ) + 1 ≤ p.val := by exact_mod_cast hp
  exact le_trans (by linarith) (neg_le_abs _)

end Leading

end Kpz.Profile.Scatter.RectangleModule
