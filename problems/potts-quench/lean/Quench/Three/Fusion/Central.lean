module

public import Quench.Three.Fusion.QEnvelope

/-!
# The central bound for the normalized transfers

On each vertical edge the square of the modulus is a central value of
the inversion product. A maximum principle therefore yields estimates
independent of the number of sites.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Inversion Real

variable {t : ℂ}

theorem central_of_edge {g : ℂ → ℂ}
    (hd : ∀ t ∈ strip, DifferentiableAt ℂ g t)
    (hm : ∀ t ∈ strip, g (-star t) = star (g t))
    (hb : ∀ t : ℂ, t.re = 1/2 → ‖g t‖ ≤ √3)
    (hv : ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ strip, ‖g t‖ ≤ exp (A * (1+|t.im|)))
    (h : t ∈ strip) : ‖g t‖ ≤ √3 := by
  have hs {z : ℂ} (hz : z ∈ band) : z-1/2 ∈ strip := by
    obtain ⟨hl,hr⟩ := hz
    simp [strip,abs_le]
    constructor <;> linarith
  have hv' : Vertical (fun z => g (z-1/2)) := by
    obtain ⟨A,hA,H⟩ := hv
    refine ⟨A,hA,fun z hz => ?_⟩
    simpa using H _ (hs hz)
  rw [← add_sub_cancel_right t (1/2)]
  refine hv'.maximum ?_ ?_ ?_ (central_band h)
  · exact fun z hz => ((hd _ (hs hz)).comp z (f := fun z => z-1/2)
      (by fun_prop)).differentiableWithinAt
  · intro z hz
    rw [← norm_star, ← hm _ (hs (band_of_left hz))]
    exact hb _ (by simp [hz])
  · exact fun z hz => hb _ (by simp [hz]; norm_num)

theorem edge_of_pair {g : ℂ → ℂ}
    (hm : ∀ t ∈ strip, g (-star t) = star (g t))
    (hb : ∀ t : ℂ, t.re = 0 → ‖g (t-1/2)*g (t+1/2)‖ ≤ 3)
    (h : t.re = 1/2) : ‖g t‖ ≤ √3 := by
  have hs : (t-1/2).re = 0 := by simp [h]
  have H := hb _ hs
  rw [Level.mirror hs, sub_add_cancel, hm _ (by simp [strip,h]), norm_mul, norm_star, ← sq] at H
  exact le_sqrt_of_sq_le H

theorem pair_norm_le {z : ℂ} (h : ‖z‖ ≤ 2) : ‖1+z‖ ≤ 3 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  linarith

namespace Level

variable {n : ℕ} (L : Level n) (β : Bulk ell)

theorem B_edge (hn : 0 < n) (h : t.re = 1/2) : ‖L.B β t‖ ≤ √3 := by
  refine edge_of_pair (fun _ => L.B_mirror β) ?_ h
  intro z hz
  rw [L.B_shift β hz]
  exact pair_norm_le (L.y_centre hn hz)

theorem C_edge (hn : 0 < n) (h : t.re = 1/2) : ‖L.C β t‖ ≤ √3 := by
  refine edge_of_pair (fun z _ => L.C_mirror β z) ?_ h
  intro z hz
  rw [L.C_shift β (by simp [hz])]
  exact pair_norm_le (L.z_bound hn (by simp [strip,hz]))

theorem B_bound (hn : 0 < n) (h : t ∈ strip) : ‖L.B β t‖ ≤ √3 := by
  refine central_of_edge (fun _ => L.B_diff β) (fun _ => L.B_mirror β)
    (fun _ => L.B_edge β hn) ⟨n*128, by positivity, fun z hz => ?_⟩ h
  rw [B, norm_div, norm_pow, mul_assoc]
  refine (div_le_self (norm_nonneg _) (one_le_pow₀ (P_lower β hz))).trans ?_
  simpa using L.V_envelope (z+1/2)

theorem C_bound (hn : 0 < n) (h : t ∈ strip) : ‖L.C β t‖ ≤ √3 := by
  obtain ⟨A,hA,H⟩ := C_envelope β
  refine central_of_edge ?_ (fun z _ => L.C_mirror β z)
    (fun _ => L.C_edge β hn) ⟨n*A, by positivity, fun z hz => ?_⟩ h
  · intro z hz
    have hh : |z.re| ≤ 1/2 := hz
    exact L.C_diff β (by linarith) (.inl (by linarith))
  rw [mul_assoc]
  exact H L z (.inl hz)

end Level

end Quench.Potts.Three.Spectral
end
