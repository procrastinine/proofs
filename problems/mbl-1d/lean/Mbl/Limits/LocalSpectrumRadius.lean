module

public import Mbl.Limits.LocalSpectrumProjection

/-!
# Thermal approximants on a rounded spatial interval

For a search distance R rounded up to the next integer, assume the
centered energy in the interval has norm at most C√R and its covariance
misses the full energy overlap by at most C exp(−cR). The rounding and
the covariance cost are uniform over every volume and every spatial
prefactor M ≥ 1.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace Slow

/-- Spatial radius in a trial observable of scale n. -/
def radius (g η M : ℝ) (n : ℕ) : ℝ := ⌈M * size g η n⌉₊

variable {g η C c M : ℝ}

/-- A threshold independent of the overlap, the spatial prefactor
and the dimension suffices for both deterministic error estimates. -/
theorem radius_bounds (hg : 0 < g) (hη : 0 ≤ η) (hC : 0 < C) (hc : 0 < c) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ M : ℝ, 1 ≤ M → ∀ n : ℕ, N ≤ n →
      radius g η M n ≤ 2 * (M * size g η n) ∧
      C * Real.exp (-c * radius g η M n) ≤ error g C n := by
  let N := max 3 ⌈Real.exp (1 + g/c)⌉₊
  refine ⟨N,le_max_left _ _,fun M hM n hn => ?_⟩
  have hn₁ : 1 ≤ (n : ℝ) := by
    exact_mod_cast (show 1 ≤ n from (by norm_num : 1 ≤ 3).trans
      ((le_max_left _ _).trans hn))
  have hex : Real.exp (1 + g/c) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  have hlog : 1 + g/c ≤ Real.log (2*n) := by
    have h := Real.log_le_log (Real.exp_pos _) (show Real.exp (1 + g/c) ≤ 2*n by linarith)
    rwa [Real.log_exp] at h
  have hl : 1 ≤ Real.log (2*n) :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ g/c)).trans hlog
  have hs : (n : ℝ) * Real.log (2*n) ≤ M * size g η n := by
    unfold size
    have he := Real.one_le_exp_iff.mpr (show 0 ≤ (η*g)*n by positivity)
    have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (zero_le_one.trans hl)
    exact (le_mul_of_one_le_right hp he).trans
      (le_mul_of_one_le_left (mul_nonneg hp (Real.exp_pos _).le) hM)
  have h1 : 1 ≤ M * size g η n :=
    (one_le_mul_of_one_le_of_one_le hn₁ hl).trans hs
  constructor
  · unfold radius
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans h1)]
  · have hd : g * n ≤ c * radius g η M n := by
      have hq : g ≤ Real.log (2*n) * c := (div_le_iff₀ hc).mp (by linarith)
      have hw : (n : ℝ) * Real.log (2*n) ≤ radius g η M n := hs.trans (Nat.le_ceil _)
      linarith [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) n),
        mul_le_mul_of_nonneg_left hw hc.le]
    exact mul_le_mul (le_mul_of_one_le_right hC.le (one_le_pow₀ hn₁))
      (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)

end Slow

namespace Dynamics

open Slow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : Dynamics E} {x : E} {g η C c f M : ℝ}

/-- Deterministic input from two nearly conserved cuts. F is the full
thermal covariance and f is its uniform positive lower bound. -/
structure CutTrials (D : Dynamics E) (x : E) (g η C c f M : ℝ) : Prop where
  probe : ‖x‖ ≤ 1
  floor_pos : 0 < f
  floor_le : f ≤ 1
  distance : 1 ≤ M
  overlap : ∃ F : ℂ, f ≤ ‖F‖ ∧ ∀ n : ℕ, 3 ≤ n → ∃ A v : E,
    HasDerivAt (fun t => D.U t A) v 0 ∧
    ‖A‖ ≤ C * √(radius g η M n) ∧ ‖v‖ ≤ error g C n ∧
    ‖⟪x,A⟫_ℂ - F‖ ≤ C * Real.exp (-c * radius g η M n)

theorem CutTrials.trials (h : D.CutTrials x g η C c f M) (hC : 0 < C)
    {N : ℕ} (hN : 3 ≤ N) (hb : ∀ n : ℕ, N ≤ n →
      radius g η M n ≤ 2 * (M * size g η n) ∧
      C * Real.exp (-c * radius g η M n) ≤ error g C n) :
    D.Trials x g η C N f (2*C^2*M) := by
  have hM := zero_lt_one.trans_le h.distance
  obtain ⟨F,hF,hw⟩ := h.overlap
  refine ⟨h.probe,h.floor_pos,h.floor_le,by positivity,fun n hn => ?_⟩
  obtain ⟨A,v,hv,ha,hd,he⟩ := hw n (hN.trans hn)
  obtain ⟨hr,hc⟩ := hb n hn
  refine ⟨A,v,hv,?_,hd,?_⟩
  · have hp : 0 ≤ radius g η M n := Nat.cast_nonneg _
    have hn₁ := pow_le_pow_left₀ (norm_nonneg _) ha 2
    rw [mul_pow,Real.sq_sqrt hp] at hn₁
    exact hn₁.trans ((mul_le_mul_of_nonneg_left hr (sq_nonneg _)).trans_eq (by ring))
  · rw [← inner_conj_symm, Complex.norm_conj]
    rw [norm_sub_rev] at he
    linarith [norm_le_norm_sub_add F ⟪x,A⟫_ℂ]

/-- For fixed deterministic parameters, a single constant works for
all families of finite volumes and all limits of their autocorrelations.
Only the finite volumes need the two-cut approximants. -/
theorem CutTrials.local_spectrum (hg : 0 < g) (hη : 0 ≤ η) (hC : 0 < C) (hc : 0 < c) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {f M : ℝ}
      {H : ℕ → Type*} [∀ i, NormedAddCommGroup (H i)]
      [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
      {F : ∀ i, Dynamics (H i)} {y : ∀ i, H i} {σ : ℕ → Measure ℝ},
      (∀ i, (F i).CutTrials (y i) g η C c f M) →
      (∀ i t, ⟪y i,(F i).U t (y i)⟫_ℂ = charFun (σ i) t) →
      (∀ i, (F i).SlowWindows (y i) η (κ * f^(3+η) / M) (σ i)) ∧
      ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        {G : Dynamics V} {z : V} {ν : Measure ℝ},
        (∀ t, ⟪z,G.U t z⟫_ℂ = charFun ν t) →
        (∀ t, Tendsto (fun i => ⟪y i,(F i).U t (y i)⟫_ℂ) atTop (𝓝 ⟪z,G.U t z⟫_ℂ)) →
        G.SlowWindows z η (κ * f^(3+η) / M) ν := by
  obtain ⟨N,hN,hr⟩ := radius_bounds hg hη hC hc
  obtain ⟨k,hk⟩ := calibrate hg hη hC N
  refine ⟨k/(2*C^2),div_pos hk.pos (by positivity),?_⟩
  intro f M H _ _ _ F y σ h hσ
  have ht (i : ℕ) := (h i).trials hC hN (hr M (h i).distance)
  rw [show k/(2*C^2) * f^(3+η) / M = k * f^(3+η) / (2*C^2*M) by ring]
  refine ⟨fun i => (ht i).finite_windows hk (hσ i),?_⟩
  intro V _ _ _ G z ν hν hl
  exact Trials.volume_windows hk ht hσ hν hl

end Dynamics

end Mbl.Limits
