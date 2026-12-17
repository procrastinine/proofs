import Kpz.ThermalVertex.Graph

/-!
# Lower current response for spectral graph families

The physical test installs the train identity for every member of
the family. The scalar response requires growth of the register
variance, together with tracial absorption for each fixed register.
No uniform absorption rate is needed for this lower bound.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
open Kpz.ThermalState.Block
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {R : Gate α d}
    {s : ℕ} {Λ B t u c C K : ℝ} {v : Fin N → ℝ}

open Filter

variable [NeZero d] {η : Bond d} {β σ : ℝ} {y : Fin N → ℝ}
    {ι : ℕ → Type} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ j, Nonempty (ι j)] {S : Kpz.LaxFamily.Setting N d}

theorem spectral_responses (g : GibbsLimit η β) (A : ∀ s, Rep S.𝔤 (ι s))
    (he : η.h = toCfg S.h) (hy : y ≠ 0)
    (ht : Test S.V S.h σ (S.V.act y)) (hv : S.V.act v ≠ 0)
    (hK : 1 ≤ K) (hc : 0 < c) (hu : UniformGate S.V v K c)
    (hA : ∀ᶠ s : ℕ in atTop, (∀ b, ‖(A s).T b‖ ≤ K*s) ∧
      c*(K*s)^2 ≤ (A s).cT ∧ Nonempty (AbsorbingGraph S (A s))) :
    g.PhysicalResponses (S.V.act v) (ThermalCurrent.weight η (S.V.act v) σ β) := by
  obtain ⟨B,L,hB,hL,hg⟩ := hu
  refine physicalResponses g A he S.h_inv hy ht hv
    (show 1 ≤ 8*B from hB.trans (le_mul_of_one_le_left (zero_lt_one.trans_le hB).le (by norm_num))) ?_
  filter_upwards [eventually_ge_atTop L] with Λ hΛ
  filter_upwards [eventually_ge_atTop 1,hA] with s hs h
  obtain ⟨hb,ha,⟨X⟩⟩ := h
  have hp : 0 < (A s).cT := lt_of_lt_of_le (by positivity) ha
  refine select_gate X.gate (X.fresh.mono fun _ hx => hx η β) hs (hL.trans hΛ) ?_
  intro Λ' hl _
  exact ⟨X.train he hy ht _,X.input he hv hp _,
    hg _ (A s) _ s Λ' hs (hΛ.trans hl) hb ha ⟨X.Sec⟩ (X.intertwines _)⟩

omit [NeZero d] in
/-- Quadratic growth of the normalized trace coefficient is enough to
control both the operator norm and the variance. -/
theorem quadratic_growth (A : ∀ s, Rep G (ι s)) {lo hi : ℝ}
    (hl : 0 < lo) (hg : ∀ᶠ s : ℕ in atTop,
      lo*(s:ℝ)^2 ≤ (A s).cT ∧ (A s).cT ≤ hi*(s:ℝ)^2) :
    ∃ K c : ℝ, 1 ≤ K ∧ 0 < c ∧ ∀ᶠ s : ℕ in atTop,
      (∀ b, ‖(A s).T b‖ ≤ K*s) ∧ c*(K*s)^2 ≤ (A s).cT := by
  let K := max 1 (Real.sqrt ((N:ℝ)*hi))
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K,lo/K^2,hK,by positivity,?_⟩
  filter_upwards [hg] with s hs
  constructor
  · intro b
    have h := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg N : 0 ≤ (N:ℝ)))
    rw [← mul_assoc,Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)] at h
    exact (generator_bound (A s) b).trans
      (h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)))
  · exact (show lo/K^2 * (K*s)^2 = lo*(s:ℝ)^2 by field_simp).le.trans hs.1

end Kpz.ThermalVertex
