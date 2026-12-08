import Kpz.Fibre.Op

/-!
# Matrix elements of fibre operators as Abel limits

eq:fiber-anchored at every `k`, in Abel-summed form.

For `M` commuting with `𝖲` and vectors `A`, `B` with fibres `a`, `b` at `k`:

* `inner_Jz_abel`: for `ζ = r e^{-ik}`, `0 ≤ r < 1`,
  `⟨J A, M J B⟩ = ⟨R_ζ A, M B⟩ + ⟨A, M R_ζ B⟩ - ⟨A, M B⟩`, and
  `⟨A, M R_ζ B⟩ = Σ_{n≥0} ζ^n ⟨A, M 𝖲^n B⟩`, `⟨R_ζ A, M B⟩ = Σ_{n≥0} \bar ζ^n ⟨𝖲^n A, M B⟩`
  (`hasSum_inner_Rz_right`, `hasSum_inner_Rz_left`): the Poisson–Abel mean of the series
  `Σ_m e^{-ikm} ⟨A, M 𝖲^m B⟩` of eq:fiber-anchored.
* `inner_fibOp_of_hasFib`: if these means converge as `r ↑ 1`, the limit is `⟨a, M(k) b⟩`.
* `norm_inner_fibOp_le_of_hasFib`: a bound for the means gives a bound for `⟨a, M(k) b⟩`.
  This replaces the almost-everywhere boundary values of the manuscript (lem:column,
  cor:mixed, rem:uniform-null): the bounds on the open disc are used directly, at every `k`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Fibre

open Kpz.Setting

variable {d : ℕ} [NeZero d]

/-- The Abel formula for the compressions. -/
theorem inner_Jz_abel {M : Hs d →L[ℂ] Hs d} (hM : ShComm M) (k : ℝ) {r : ℝ} (h0 : 0 ≤ r)
    (h1 : r < 1) (A B : Hs d) :
    ⟪Jz k r A, M (Jz k r B)⟫_ℂ
      = ⟪Rz (zk k r) A, M B⟫_ℂ + ⟪A, M (Rz (zk k r) B)⟫_ℂ - ⟪A, M B⟫_ℂ := by
  have hζ : ‖zk k r‖ < 1 := by rw [norm_zk k h0]; exact h1
  have hr : (0 : ℝ) ≤ 1 - r ^ 2 := by nlinarith
  rw [← resolvent_identity hζ hM, Jz_apply, Jz_apply, map_smul, inner_smul_left, inner_smul_right,
    norm_zk k h0, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hr]

lemma hasSum_inner_Rz_right {ζ : ℂ} (hζ : ‖ζ‖ < 1) (M : Hs d →L[ℂ] Hs d) (A B : Hs d) :
    HasSum (fun n : ℕ => ζ ^ n * ⟪A, M (Sh (n : ℤ) B)⟫_ℂ) ⟪A, M (Rz ζ B)⟫_ℂ := by
  have h := (hasSum_Rz hζ B).mapL ((innerSL ℂ A).comp M)
  have e : ∀ v, ((innerSL ℂ A).comp M) v = ⟪A, M v⟫_ℂ := fun v => rfl
  simp only [e, map_smul, inner_smul_right] at h
  exact h

lemma hasSum_inner_Rz_left {ζ : ℂ} (hζ : ‖ζ‖ < 1) (A C : Hs d) :
    HasSum (fun n : ℕ => conj (ζ ^ n) * ⟪Sh (n : ℤ) A, C⟫_ℂ) ⟪Rz ζ A, C⟫_ℂ := by
  have h := (hasSum_Rz hζ A).mapL (innerSL ℂ C)
  have e : ∀ v, (innerSL ℂ C) v = ⟪C, v⟫_ℂ := fun v => rfl
  simp only [e, inner_smul_right] at h
  have h2 := h.map (starRingEnd ℂ) Complex.continuous_conj
  rw [inner_conj_symm] at h2
  convert h2 using 1
  funext n
  simp only [Function.comp_apply, map_mul, inner_conj_symm]

lemma HasFib.eventually_norm_le {k : ℝ} {B b : Hs d} (h : HasFib k B b) :
    ∀ᶠ r in 𝓝[<] 1, ‖Jz k r B‖ ≤ ‖b‖ + 1 :=
  ((tendsto_order.1 h.tendsto_norm).2 _ (lt_add_one _)).mono fun _ hr => hr.le

/-- The compressions between fibres and between the vectors themselves have the same limit. -/
theorem wf_sub_tendsto (M : Hs d →L[ℂ] Hs d) {k : ℝ} {A B a b : Hs d} (hA : HasFib k A a)
    (hB : HasFib k B b) :
    Tendsto (fun r => wf M k a b r - ⟪Jz k r A, M (Jz k r B)⟫_ℂ) (𝓝[<] 1) (𝓝 0) := by
  have hg : Tendsto (fun r => ‖Jz k r (A - a)‖ * (‖M‖ * ‖b‖)
      + ‖Jz k r A‖ * (‖M‖ * ‖Jz k r (B - b)‖)) (𝓝[<] 1) (𝓝 0) := by
    have h1 := hA.2.mul_const (‖M‖ * ‖b‖)
    have h2 := hA.tendsto_norm.mul (hB.2.const_mul ‖M‖)
    have h3 := h1.add h2
    rw [zero_mul, mul_zero, mul_zero, add_zero] at h3
    exact h3
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
  filter_upwards [ev_unit] with r hr
  unfold wf
  have e : ⟪Jz k r a, M (Jz k r b)⟫_ℂ - ⟪Jz k r A, M (Jz k r B)⟫_ℂ
      = ⟪Jz k r a - Jz k r A, M (Jz k r b)⟫_ℂ + ⟪Jz k r A, M (Jz k r b - Jz k r B)⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_inner_le_norm _ _).trans ?_
    rw [← map_sub, ← norm_neg (Jz k r (a - A)), ← map_neg, neg_sub]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have := M.le_opNorm (Jz k r b)
    rwa [norm_Jz k hr.1.le hr.2 hB.1] at this
  · refine (norm_inner_le_norm _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← map_sub, ← norm_neg (Jz k r (B - b)), ← map_neg, neg_sub]
    exact M.le_opNorm _

/-- **eq:fiber-anchored in Abel form**: if `A`, `B` have the fibres `a`, `b` at `k` and the
compressions `⟨J A, M J B⟩` converge, the limit is `⟨a, M(k) b⟩`. -/
theorem inner_fibOp_of_hasFib {M : Hs d →L[ℂ] Hs d} {k : ℝ} {A B : Hs d} {a b : Kf d}
    (hA : HasFib k A (a : Hs d)) (hB : HasFib k B (b : Hs d)) {L : ℂ}
    (h : Tendsto (fun r => ⟪Jz k r A, M (Jz k r B)⟫_ℂ) (𝓝[<] 1) (𝓝 L)) :
    ⟪a, fibOp M k b⟫_ℂ = L := by
  refine inner_fibOp_of_tendsto ?_
  have h1 := (wf_sub_tendsto M hA hB).add h
  rw [zero_add] at h1
  refine h1.congr fun r => ?_
  ring

/-- A bound for the compressions `⟨J A, M J B⟩` near `r = 1` bounds `⟨a, M(k) b⟩`. -/
theorem norm_inner_fibOp_le_of_hasFib {M : Hs d →L[ℂ] Hs d} {k : ℝ} {A B : Hs d} {a b : Kf d}
    (hA : HasFib k A (a : Hs d)) (hB : HasFib k B (b : Hs d)) {C : ℝ → ℝ} {C0 : ℝ}
    (h : ∀ r : ℝ, 0 < r → r < 1 → ‖⟪Jz k r A, M (Jz k r B)⟫_ℂ‖ ≤ C r)
    (hC : Tendsto C (𝓝[<] 1) (𝓝 C0)) : ‖⟪a, fibOp M k b⟫_ℂ‖ ≤ C0 := by
  rw [inner_fibOp]
  have h1 := tendsto_ulim (bdd_wf M k a.2 b.2)
  have h2 := h1.sub ((wf_sub_tendsto M hA hB).mono_left UF_le)
  rw [sub_zero] at h2
  refine le_of_tendsto_of_tendsto h2.norm (hC.mono_left UF_le)
    (Filter.Eventually.filter_mono UF_le ?_)
  filter_upwards [ev_unit] with r hr
  have e : wf M k (a : Hs d) (b : Hs d) r
      - (wf M k (a : Hs d) (b : Hs d) r - ⟪Jz k r A, M (Jz k r B)⟫_ℂ)
      = ⟪Jz k r A, M (Jz k r B)⟫_ℂ := by ring
  rw [e]
  exact h r hr.1 hr.2

end Kpz.Fibre
