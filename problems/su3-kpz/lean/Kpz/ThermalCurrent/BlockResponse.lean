import Kpz.ThermalCurrent.Renewal

/-!
# How a nonzero static overlap survives scattering

Use a register of size \(s\) at rapidity \(u=\Lambda s\), as in et:eq:22.
Normalize the spin by \(s\), the renewal operator by \(u^2\), and the
pairing by \(\Lambda/s\). The mean block length is absorbed into the
functional. For each fixed large \(\Lambda\) we can take \(s\ge\Lambda^2\),
so both the error \(O(1/s)\) on the spin and the error \(O(\Lambda/s)\)
on the pairing are bounded by \(O(1/\Lambda)\).

A lower bound on the modulus of the scalar multiplier is unnecessary.
We compare the resolvent vector multiplied by this scalar directly
with the register spin, then test their difference.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace Kpz.ThermalCurrent

/-- The estimates on the adjoint part of a single register.
Here q is its normalized charge, y is the normalized renewal sum,
and f is the contribution of blocks meeting the local current.
The number L is the current paired with the ordered spin pairs. -/
structure BlockResponse (L b : ℂ) (s Λ c D : ℝ) where
  H : Type
  [space : NormedAddCommGroup H]
  [innerSpace : InnerProductSpace ℂ H]
  P : H →ₗ[ℂ] H
  law : Renewal P ((Λ*s)^2) D
  f : H →L[ℂ] ℂ
  q : H
  y : H
  a : ℂ
  v : ℂ
  weight : c ≤ ‖v‖
  bounded : ‖a‖ ≤ D
  local_bound : ‖f‖ ≤ D
  local_response : ‖v*L - f q‖ ≤ D/Λ
  spin : ‖((((Λ*s)^2:ℝ):ℂ) • (q - P q)) - a • q‖ ≤ D/Λ
  source : ‖q - (((Λ*s)^2:ℝ):ℂ) • (y - P y)‖ ≤ D/Λ
  pairing : ‖f y - ((Λ/s:ℝ):ℂ)*b‖ ≤ D/Λ

attribute [instance] BlockResponse.space BlockResponse.innerSpace

variable {L b : ℂ} {s Λ c D : ℝ}

/-- No sign or phase condition on a is required. -/
theorem BlockResponse.residual (R : BlockResponse L b s Λ c D) (hs : 0 < s)
    (hl : 0 < Λ) (hd : 0 < D) :
    ‖R.q - R.a • R.y‖ ≤ D * (D / Λ + D * (D / Λ)) := by
  let w : ℂ := (((Λ*s)^2:ℝ):ℂ)
  have he : w • ((R.q - R.a • R.y) - R.P (R.q - R.a • R.y)) =
      (w • (R.q - R.P R.q) - R.a • R.q) +
      R.a • (R.q - w • (R.y - R.P R.y)) := by
    rw [map_sub,map_smul]
    module
  refine (R.law.bound (by positivity) hd _).trans (mul_le_mul_of_nonneg_left ?_ hd.le)
  rw [he]
  refine (norm_add_le ..).trans (add_le_add R.spin ?_)
  rw [norm_smul]
  exact mul_le_mul R.bounded R.source (norm_nonneg _) hd.le

/-- A quantitative estimate with constants independent of the register
dimension and of the number of irreducible summands. -/
theorem BlockResponse.estimate (R : BlockResponse L b s Λ c D) (hs : 0 < s)
    (hl : 0 < Λ) (hd : 0 < D) :
    c * ‖L‖ ≤ (D + D^2 + D^3 + D^4) / Λ + D * (Λ/s) * ‖b‖ := by
  have h₁ := R.residual hs hl hd
  have h₂ : ‖R.v*L‖ ≤ D/Λ + ‖R.f R.q‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add_left R.local_response _)
  have h₃ : ‖R.f R.q‖ ≤ D * (D * (D / Λ + D * (D / Λ))) + D * ‖R.f R.y‖ := by
    refine (norm_le_norm_sub_add _ (R.a * R.f R.y)).trans (add_le_add ?_ ?_)
    · rw [← smul_eq_mul, ← map_smul, ← map_sub]
      exact (R.f.le_of_opNorm_le R.local_bound _).trans
        (mul_le_mul_of_nonneg_left h₁ hd.le)
    · rw [norm_mul]
      gcongr
      exact R.bounded
  have h₄ : ‖R.f R.y‖ ≤ D/Λ + (Λ/s) * ‖b‖ := by
    refine (norm_le_norm_sub_add _ _).trans (add_le_add R.pairing ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hl hs)]
  rw [norm_mul] at h₂
  calc
    _ ≤ ‖R.v‖ * ‖L‖ := mul_le_mul_of_nonneg_right R.weight (norm_nonneg _)
    _ ≤ D/Λ + (D * (D * (D / Λ + D * (D / Λ))) + D * (D/Λ + (Λ/s) * ‖b‖)) :=
      h₂.trans (add_le_add_right (h₃.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left h₄ hd.le) _)) _)
    _ = _ := by ring

/-- The two-parameter regime leaves the ratio of rapidity to register
size free until after the static overlap has been computed. -/
def Responses (I : ℝ → Measure ℝ) (L : ℂ) : Prop :=
  ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ Λ : ℝ in atTop, ∃ B r : ℝ,
    0 < B ∧ 0 < r ∧ ∃ s₀ : ℕ, ∀ᵐ k, ∃ F : Realization (I k),
      ∀ s : ℕ, s₀ ≤ s → |k| * (s:ℝ)^2 ≤ r →
        ∃ R : Cut F.V F.x, ‖R.b‖ ≤ B * (s:ℝ)^2 ∧
          Nonempty (BlockResponse L ⟪F.x, R.b⟫_ℂ s Λ c D)

theorem Responses.overlap {I : ℝ → Measure ℝ} (h : Responses I L) (hn : L ≠ 0) :
    Overlap I := by
  obtain ⟨c,D,hc,hd,he⟩ := h
  have hn' := norm_pos_iff.mpr hn
  obtain ⟨Λ,⟨B,r,hB,hr,s₀,hk⟩,hΛ,hlarge⟩ := (he.and ((eventually_gt_atTop (0:ℝ)).and
    (eventually_ge_atTop ((D + D^2 + D^3 + D^4) / (c * ‖L‖/2))))).exists
  have hsmall : (D + D^2 + D^3 + D^4) / Λ ≤ c * ‖L‖/2 := by
    rw [div_le_iff₀ hΛ, mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hlarge
  refine ⟨(c * ‖L‖/2)/(D*Λ),B,r,by positivity,hB,hr,max 1 s₀,?_⟩
  filter_upwards [hk] with k h
  obtain ⟨F,hF⟩ := h
  refine ⟨F,fun s hs hks => ?_⟩
  obtain ⟨hs',hs₀⟩ := max_le_iff.mp hs
  have hs₁ : 0 < (s:ℝ) := by exact_mod_cast hs'
  obtain ⟨R,hR,⟨hr⟩⟩ := hF s hs₀ hks
  refine ⟨R,hR,?_⟩
  have ht := hr.estimate hs₁ hΛ hd
  have hmul : c * ‖L‖ / 2 ≤ D * (Λ / s) * ‖⟪F.x,R.b⟫_ℂ‖ := by linarith
  field_simp at hmul ⊢
  linarith

end Kpz.ThermalCurrent
