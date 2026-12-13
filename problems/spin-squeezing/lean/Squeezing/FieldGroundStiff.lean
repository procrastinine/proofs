module

public import Squeezing.FieldGroundConverse

@[expose] public section

/-!
# From axial stiffness to ground-state squeezing

An energy cost proportional to charge squared over volume bounds the charge
fluctuation in every state near the spectral edge. A field of strength A/N²
preserves that energy scale. It also selects a macroscopic polarization once
A is large enough compared with the energy cost of an ordered trial.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators FieldRotation
open scoped InnerProductSpace

variable {N : ℕ} {H : Op N} {E C R a m B d κ A e : ℝ} {v ψ : Space N}

/-- Axial stiffness with a finite-volume correction d/N in the energy.
The spectral lower edge is denoted by E. -/
def Stiff (H : Op N) (E κ d : ℝ) : Prop :=
  ∀ w : Space N, ‖w‖ = 1 →
    κ*‖jz N w‖^2 ≤ (N:ℝ)*(expval H w-E)+d

theorem Stiff.window (hs : Stiff H E κ d) (hk : 0 < κ) (hu : ‖v‖ = 1)
    (he : (N : ℝ)*(expval H v-E) ≤ C) :
    Window H E C (Real.sqrt ((C+d)/κ)) v := by
  refine ⟨hu,he,Real.le_sqrt_of_sq_le ?_⟩
  rw [le_div_iff₀ hk]
  linarith only [hs v hu, he]

def probe (H : Op N) (A : ℝ) : Op N := field H (jx N) (A / (N:ℝ)^2)

theorem probe_symmetric (hs : H.toLinearMap.IsSymmetric) (A : ℝ) :
    (probe H A).toLinearMap.IsSymmetric :=
  hs.sub (LinearMap.IsSymmetric.smul (Complex.conj_ofReal (A/(N:ℝ)^2)) (x_symmetric N))

/-- A finite comparison with an arbitrary unit trial at zero field. -/
theorem probe_comparison (hN : 0 < (N : ℝ)) (g : Ground (probe H A) e ψ)
    (v : Space N) (hv : ‖v‖ = 1) (E : ℝ) :
    (N:ℝ)*(expval H ψ-E) ≤ (N:ℝ)*(expval H v-E) +
      A/N*(expval (jx N) ψ - expval (jx N) v) := by
  have ht := g.minimum v
  rw [hv, one_pow, mul_one, ←g.mean, probe, field_form, field_form] at ht
  field_simp at ht ⊢
  linarith only [ht]

theorem mean_magnitude (v : Space N) (hv : ‖v‖ = 1) :
    |expval (jx N) v| ≤ N/2 := (mean_le_norm _ hv).trans (x_norm hv)

/-- Every ground vector at field A/N² lies at mean energy at most A/N
above the zero-field spectral edge. -/
theorem probe_energy (hN : 0 < (N : ℝ)) (hA : 0 < A) (g : Ground (probe H A) e ψ)
    (g₀ : Ground H E v) : (N:ℝ)*(expval H ψ-E) ≤ A := by
  have ht := probe_comparison hN g v g₀.unit E
  rw [g₀.mean, sub_self, mul_zero, zero_add] at ht
  apply ht.trans
  have h : expval (jx N) ψ - expval (jx N) v ≤ N := by
    linarith only [(abs_le.mp (mean_magnitude ψ g.unit)).2,
      (abs_le.mp (mean_magnitude v g₀.unit)).1]
  exact (mul_le_mul_of_nonneg_left h (div_pos hA hN).le).trans
    (div_mul_cancel₀ _ hN.ne').le

/-- A magnetized state of excess energy at most C/N suffices to force
polarization in every ground state at field A/N², when A m ≥ 2C. -/
theorem probe_magnetization (hN : 0 < (N:ℝ)) (hA : 0 < A)
    (g : Ground (probe H A) e ψ) (hE : ∀ w, E * ‖w‖^2 ≤ expval H w)
    (hv : ‖v‖ = 1) (he : (N:ℝ)*(expval H v-E) ≤ C)
    (hx : m*N ≤ expval (jx N) v) (hstrong : 2*C ≤ A*m) :
    m/2*N ≤ expval (jx N) ψ := by
  have hlow := hE ψ
  rw [g.unit, one_pow, mul_one] at hlow
  have h0 := mul_nonneg hN.le (sub_nonneg.mpr hlow)
  have ht := probe_comparison hN g v hv E
  have h : 0 ≤ C + A/N*(expval (jx N) ψ - expval (jx N) v) :=
    h0.trans (ht.trans (add_le_add_left he _))
  field_simp at h
  apply (mul_le_mul_iff_of_pos_left hA).mp
  linarith only [h, mul_le_mul_of_nonneg_left hx hA.le, mul_le_mul_of_nonneg_left hstrong hN.le]

/-- The response argument is replaced here by a direct energy estimate.
No simplicity or lower bound on the excitation gap is needed. -/
theorem Stiff.probe_squeezing (hs : Stiff H E κ d) (hk : 0 < κ)
    (hN : 0 < (N:ℝ)) (hA : 0 < A) (hm : 0 < m)
    (g : Ground (probe H A) e ψ) {u : Space N} (g₀ : Ground H E u)
    (hv : ‖v‖ = 1) (he : (N:ℝ)*(expval H v-E) ≤ C)
    (hx : m*N ≤ expval (jx N) v) (hstrong : 2*C ≤ A*m) :
    m/2*N ≤ expval (jx N) ψ ∧ ‖jz N ψ‖ ≤ Real.sqrt ((A+d)/κ) ∧
    Conjecture.squeezeWitness ψ (tiltCost (m/2) (Real.sqrt ((A+d)/κ))/N) := by
  have hw := hs.window hk g.unit (probe_energy hN hA g g₀)
  have hm' := probe_magnetization hN hA g g₀.minimum hv he hx hstrong
  exact ⟨hm', hw.charge, tilted_witness hN (by positivity) hw.unit hm' hw.charge⟩

end Squeezing.FieldGround
