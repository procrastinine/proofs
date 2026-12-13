module

public import Quench.Three.Second
public import Quench.Three.Characters.CycleBasis

/-!
# Identification of the first neutral excitation in the full colour basis
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Second

open Matrix Real Spectral Quench.Potts.Three.Modular
open scoped Classical ComplexOrder

variable {n : ℕ} {r e : ℝ}

local notation "X" => (Fin n → Colour)

/-- Any vector fixed by a simultaneous shift of all colours has an
overlapping simultaneous eigenvector with trivial colour charge. -/
theorem neutral_level {v : X → ℂ} (hv : v ≠ 0)
    (he : (H (finRotate n)).map Complex.ofReal *ᵥ v = (e:ℂ) • v)
    (hs : ∀ a, v (fun i => a i + 1) = v a) :
    ∃ L : Level n, L.energy = e ∧ L.Neutral := by
  have h₀ : star v ⬝ᵥ v ≠ 0 := fun h => hv (dotProduct_star_self_eq_zero.mp h)
  obtain ⟨b,hb⟩ := level_basis n
  obtain ⟨i,_,hi⟩ := common_component b _ _ h₀
  obtain ⟨L,hL⟩ := hb i
  rw [← hL] at hi
  refine ⟨L,L.overlap_energy he hi,?_⟩
  refine perm_equal (Equiv.subRight (1:X)) L.v v (cycle_at L) ?_ hi
  intro a
  change v (a-1) = 1 * v a
  rw [one_mul]
  have h : v (a-1+1) = v (a-1) := hs (a-1)
  rw [sub_add_cancel] at h
  exact h.symm

theorem no_neutral :
    ∀ᶠ n : ℕ in atTop, ∀ L : Level n, L.energy = ringFirst Colour n → ¬ L.Neutral := by
  filter_upwards [uniform_joint 4.6 (show (0:ℝ)<1/1000 by norm_num),
    first_limit.eventually (lt_mem_nhds (show 0 < 2*π/15 by positivity)),
    first_below (show 2*π/15 < 4.6 by linarith [pi_lt_four])] with n h hp hu
  intro L he
  have hl := hu L.toRowLine he
  have hh : 0 < n*L.rate normalization := by
    rw [calibrated.rate_eq,he]
    exact hp
  exact (possible_first (h L hl.le) le_rfl hh hl).2.2

theorem first_neutral :
    ∀ᶠ n : ℕ in atTop, ∀ e : ℝ, (ringVacuum Colour n).energy < e →
      ∀ v : (Fin n → Colour) → ℂ, v ≠ 0 →
      (H (finRotate n)).map Complex.ofReal *ᵥ v = (e:ℂ) • v →
      (∀ a, v (fun i => a i + 1) = v a) → energy n ≤ e := by
  filter_upwards [identified,no_neutral] with n h hn
  intro e he v hv hve hs
  obtain ⟨L,hL,hc⟩ := neutral_level hv hve hs
  have ht : ringFirst Colour n < L.energy :=
    lt_of_le_of_ne (L.first_le (he.trans_eq hL.symm)) (fun hh => hn L hh.symm hc)
  exact h.1.2 ⟨ht.trans_eq hL,v,hv,hve⟩

end Quench.Potts.Three.Second
end
