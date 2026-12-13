module

public import Mbl.Heisenberg.Thermal.Memory

/-!
# Choice of interval length at a prescribed time

The error in the commutator decreases as exp(−g l), while the search
radius increases as l² exp(b l). A norm bound by that radius suffices for
every power larger than 2b/g. There is no requirement on the variance of
the thermal charge inside the selected interval.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Mbl.Counting Filter
open scoped Matrix.Norms.L2Operator Topology

variable {b g C f K ζ : ℝ} {l₀ : ℕ}

private lemma radius_exp (hg : 0 < g) (hz : 2*b/g < ζ)
    (hK : 0 < K) :
    ∃ D : ℝ, 0 < D ∧ ∀ l : ℕ,
      K * (l:ℝ)^2 * Real.exp (b*l) ≤ D * Real.exp ((ζ*g/2)*l) := by
  let a := (ζ*g/2 - b) / 2
  have ha : 0 < a := by
    unfold a
    linarith [(div_lt_iff₀ hg).mp hz]
  refine ⟨K * (a⁻¹)^2, by positivity, fun l => ?_⟩
  have hu : (l:ℝ) ≤ a⁻¹ * Real.exp (a*l) := by
    rw [← div_eq_inv_mul,le_div_iff₀ ha]
    linarith [Real.add_one_le_exp (a*l)]
  calc
    _ ≤ K * (a⁻¹ * Real.exp (a*l))^2 * Real.exp (b*l) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) hK.le)
        (Real.exp_pos _).le
    _ = _ := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add, mul_assoc K,
        mul_assoc (a⁻¹ ^ 2), ← Real.exp_add]
      rw [show a*l + a*l + b*l = ζ*g/2*l by unfold a; ring]
      ring

theorem select (hb : 0 < b) (hg : 0 < g) (hz : 2*b/g < ζ)
    (hf : 0 < f) (hK : 0 < K) (l₀ : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 1 ≤ T →
      ∃ l : ℕ, l₀ ≤ l ∧ 4 * (C * Real.exp (-g*l)) * T ≤ f ∧
        K * (l:ℝ)^2 * Real.exp (b*l) ≤ D * T^(ζ/2) := by
  obtain ⟨D,hD,hr⟩ := radius_exp hg hz hK
  let N := l₀ + ⌈4*C/f/g⌉₊
  have hN : 4*C ≤ f * Real.exp (g*N) := by
    have hi : 4*C/f/g ≤ (N:ℝ) := by
      unfold N
      rw [Nat.cast_add]
      exact (Nat.le_ceil _).trans (le_add_of_nonneg_left (by positivity))
    have ht := (div_le_iff₀ hf).mp ((div_le_iff₀ hg).mp hi)
    have hh : (N:ℝ)*g ≤ Real.exp (g*N) := by linarith [Real.add_one_le_exp (g*N)]
    exact ht.trans (by rw [mul_comm f]; exact mul_le_mul_of_nonneg_right hh hf.le)
  have hz' := lt_trans (by positivity : 0 < 2*b/g) hz
  refine ⟨D * Real.exp (ζ*g/2*(N+1)), by positivity, fun T hT => ?_⟩
  have hp := zero_lt_one.trans_le hT
  let l := N + ⌈Real.log T/g⌉₊
  have hl : (N:ℝ) + Real.log T/g ≤ l := by
    unfold l
    rw [Nat.cast_add N]
    exact add_le_add (le_refl (N:ℝ)) (Nat.le_ceil (Real.log T/g))
  have hu : (l:ℝ) ≤ (N:ℝ) + 1 + Real.log T/g := by
    unfold l
    rw [Nat.cast_add]
    linarith [Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hT) hg.le)]
  refine ⟨l,(Nat.le_add_right _ _).trans (Nat.le_add_right _ _),?_,(hr l).trans ?_⟩
  · have hlog : -g*l + Real.log T ≤ -(g*N) := by
      have h₁ := mul_le_mul_of_nonneg_right hl hg.le
      rw [add_mul,div_mul_cancel₀ _ hg.ne'] at h₁
      linarith
    have htime := Real.exp_le_exp.mpr hlog
    rw [Real.exp_add, Real.exp_log hp, Real.exp_neg (g*N)] at htime
    calc
      _ = 4*C * (Real.exp (-g*l) * T) := by ring
      _ ≤ f * Real.exp (g*N) * (Real.exp (g*N))⁻¹ :=
        mul_le_mul hN htime (by positivity) (by positivity)
      _ = f := mul_inv_cancel_right₀ (Real.exp_pos _).ne' _
  · rw [Real.rpow_def_of_pos hp, mul_assoc D, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hD.le
    apply Real.exp_le_exp.mpr
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ ζ*g/2)).trans_eq ?_
    field_simp

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {Λ : ι → Finset ℤ} {W β : ℝ} {ω : ℤ → ℝ} {c : ℝ → ℝ}

/-- The interval for a given T is fixed first. It then suffices that the
trial exists eventually in volume, with no uniformity in this threshold. -/
theorem memory_of_trials
    (h : ∀ t, Tendsto (fun j => finite (Λ j) W ω β t) l (𝓝 (c t)))
    (hb : 0 < b) (hg : 0 < g) (hz : 2*b/g < ζ)
    (hf : 0 < f) (hK : 0 < K)
    (htrial : ∀ n : ℕ, l₀ ≤ n → ∀ᶠ j in l,
      Trial (H (Λ j) W ω) β (Z (Λ j) 0) f (K * (n : ℝ)^2 * Real.exp (b*n))
        (C * Real.exp (-g*n))) :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 1 ≤ T → B * T^(-ζ) ≤ triangular c T := by
  obtain ⟨D,hD,hsel⟩ := select (C := C) hb hg hz hf hK l₀
  refine ⟨f^2 / (4 * D^2),by positivity,fun T hT => ?_⟩
  obtain ⟨n,hn,he,hr⟩ := hsel T hT
  have hp := zero_lt_one.trans_le hT
  have ht : ∀ᶠ j in l, Trial (H (Λ j) W ω) β (Z (Λ j) 0) f
      (D * T^(ζ/2)) (C * Real.exp (-g*n)) := by
    filter_upwards [htrial n hn] with j hj
    obtain ⟨A,hA,hd,ho⟩ := hj
    exact ⟨A,hA.trans hr,hd,ho⟩
  refine le_trans (le_of_eq ?_) (limit_memory h ht hf (by positivity) hp he)
  rw [mul_pow, sq (T ^ (ζ/2)), ← Real.rpow_add hp, add_halves, Real.rpow_neg hp.le]
  ring

end Mbl.Heisenberg.Thermal
