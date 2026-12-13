module

public import Squeezing.QuarticThermalAdjusted
public import Squeezing.QuarticThermalSpectatorMoment

@[expose] public section

/-!
# Exact energy crossing for any invariant modulation

Whenever the exchange graph has the required energy width and cut, the
bounds on the modulation alone ensure planar order at an exact crossing.
In particular this applies to powers of the normalized spectator spin.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators HybridCasimir HybridQuench HybridGibbs Conjecture Axial GuardHilbert
open scoped InnerProductSpace

variable {N : ℕ} {Edge : Type*} [Fintype Edge] {l r : Edge → Fin N} {J : Edge → ℝ} {U : Op N}

theorem adjusted_energy (hN : 0 < N) (h : Modulation (base l r J) U) :
    expval (adjusted (base l r J) U) (plusX N) = expval (magnet l r J 1) (plusX N) := by
  have hp : expval U (plusX N) = 1 := by
    simp [expval,h.parallel,inner_self_eq_norm_sq_to_K,plusX_norm]
  have hz : (1-U) (plusX N) = 0 := by rw [sub_apply,one_apply_eq_self,h.parallel,sub_self]
  have he : expval (curved (base l r J) (1-U)) (plusX N) =
      expval (magnet l r J 0) (plusX N) := by
    rw [expval,curved,add_apply,mul_apply_eq_comp,hz,map_zero,add_zero]
    rfl
  rw [adjusted,form_add,he,CollectiveTraces.expval_rsmul,hp,mul_one,polarized_gap hN]

theorem adjusted_upper (h : Modulation (base l r J) U) (v : Space N) (hv : ‖v‖=1) :
    expval (adjusted (base l r J) U) v ≤ expval (magnet l r J 1) v + 1/4 :=
  (h.delta v hv).2.trans (add_le_add_left (h.sandwich v).2 _)

theorem adjusted_bounds (hN : 0 < N) {D : ℝ} (habs : (∑ e, |J e|) ≤ D*N)
    (hneg : Polarized.negativeMass J ≤ N/32) (h : Modulation (base l r J) U) :
    Bounds (adjusted (base l r J) U) D := by
  refine ⟨h.symmetric,h.conserved,?_,h.plane⟩
  intro v hv
  have hw := (bounds hN l r J habs hneg (le_refl 0) zero_le_one).width v hv
  exact ⟨hw.1.trans ((h.sandwich v).1.trans (h.delta v hv).1),
    (adjusted_upper h v hv).trans (reference_width hN habs _ _ v hv)⟩

theorem adjusted_match (hN : 256 ≤ N) {D : ℝ} (hD : 0 ≤ D) (habs : (∑ e, |J e|) ≤ D*N)
    (hneg : Polarized.negativeMass J ≤ N/32) (hcut : Polarized.favorable l r J)
    (h : Modulation (base l r J) U) :
    let H := adjusted (base l r J) U
    ∃ β ∈ Set.Icc (Polarized.hot D) 64, gibbs H H β = expval H (plusX N) ∧
      (N:ℝ)^2/8 ≤ gibbs H (planar N) β :=
  aligned_order hN hD hcut (adjusted_bounds (by omega) habs hneg h)
    (adjusted_energy (by omega) h) (adjusted_upper h)

namespace Spectator

theorem modulation {a m : ℕ} (hm : 0 < m) (l r : Edge → Fin a) (J : Edge → ℝ) (k : ℕ) :
    Modulation (full m l r J) (signal a m k) :=
  ⟨base_rotational _ _ _,signal_rotational _ _ _,full_signal hm l r J k,
    signal_interval hm a k,signal_plus a hm k⟩

end Spectator
end Squeezing.QuarticThermal
