import Kpz.Profile.CoherentSmooth
import Kpz.Profile.CoherentTrace

/-!
# Correlations after a list of interchanges

The classical observable at an intermediate step is pulled back through
the entire remaining list. Its approximation cost may be estimated afresh
there. Errors on the quantum side add by unitary invariance. The resulting
bound depends linearly on the number of elementary interchanges, even
when the register dimension grows.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Kpz.CurrentBound Kpz.Rows.Gate

namespace Kpz.Profile

variable {ι X : Type} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

namespace Interchange

/-- Apply a list of updates in chronological order. -/
def chain : List (Interchange ι X μ) → Interchange ι X μ
  | [] => ⟨1, by simp, id, continuous_id, MeasurePreserving.id μ⟩
  | J :: L =>
    ⟨(chain L).U * J.U, by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc J.U, J.unitary,
        Matrix.one_mul, (chain L).unitary],
      (chain L).T ∘ J.T, (chain L).cont.comp J.cont, (chain L).invariant.comp J.invariant⟩

lemma chain_U_cons (J : Interchange ι X μ) (L : List (Interchange ι X μ)) :
    (chain (J :: L)).U = (chain L).U * J.U := rfl

lemma chain_T_cons (J : Interchange ι X μ) (L : List (Interchange ι X μ)) :
    (chain (J :: L)).T = (chain L).T ∘ J.T := rfl

end Interchange

open Interchange

namespace Coherent

variable [Nonempty ι] [CompactSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [IsFiniteMeasure μ] (C : Coherent ι X μ)

/-- Approximation of the observable associated to every remaining list
and the squared displacement at the next update. -/
def controlled (L : List (Interchange ι X μ)) (f : X → ℝ) (D : X × X → ℝ) (B δ : ℝ) : Prop :=
  ∀ (pre : List (Interchange ι X μ)) (J : Interchange ι X μ) (post : List (Interchange ι X μ)),
    L = pre ++ J :: post →
    Approximable μ D B δ (f ∘ (chain post).T) ∧ C.displacement J D ≤ B * δ ^ 6

lemma controlled_tail {L : List (Interchange ι X μ)} {J : Interchange ι X μ} {f : X → ℝ}
    {D : X × X → ℝ} {B δ : ℝ} (h : C.controlled (J :: L) f D B δ) : C.controlled L f D B δ :=
  fun pre K post he => h (J :: pre) K post (by rw [he, List.cons_append])

/-- Telescoping uses a unitary conjugation at every step. -/
theorem telescope (L : List (Interchange ι X μ)) (A : Matrix ι ι ℂ)
    {D : X × X → ℝ} (hD : Continuous D) {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 < δ)
    {f : X → ℝ} (hf : Continuous f) (h : C.controlled L f D B δ) :
    normalizedHS ((chain L).Uᴴ * A * (chain L).U - C.quant (f ∘ (chain L).T)) ≤
      normalizedHS (A - C.quant f) + (L.length : ℝ) * (3 * B ^ 2 * δ) := by
  induction L with
  | nil => simp [chain]
  | cons J L ih =>
    obtain ⟨ha, hd⟩ := h [] J L rfl
    have hstep := C.comparison_rate J hD hB hδ (hf.comp (chain L).cont) ha hd
    have hrest := ih (C.controlled_tail h)
    let K := (chain L).U
    let g := f ∘ (chain L).T
    have e :
        (chain (J :: L)).Uᴴ * A * (chain (J :: L)).U - C.quant (f ∘ (chain (J :: L)).T) =
        J.Uᴴ * (Kᴴ * A * K - C.quant g) * J.U +
          (J.Uᴴ * C.quant g * J.U - C.quant (g ∘ J.T)) := by
      rw [chain_U_cons, chain_T_cons, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul]
      simp only [K, g, Matrix.mul_assoc, Function.comp_assoc]
      abel
    rw [e]
    refine (normalizedHS_add_le _ _).trans ?_
    rw [normalizedHS_conj J.unitary, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (add_le_add hrest hstep).trans_eq (by ring)

/-- The transported two-observable trace. Here `r` controls the vector
errors for the original observables, before any interchange. -/
theorem product_correlation (L : List (Interchange ι X μ)) (A H : Matrix ι ι ℂ)
    {D : X × X → ℝ} (hD : Continuous D) {B δ r : ℝ} (hB : 1 ≤ B) (hδ : 0 < δ) (hr : 0 ≤ r)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf₂ : (∫ x, f x ^ 2 ∂μ) ≤ B ^ 2) (hg₂ : (∫ x, g x ^ 2 ∂μ) ≤ B ^ 2)
    (ha : C.errorSq A (fun x => (f x : ℂ)) ≤ r ^ 2)
    (hh : C.errorSq H (fun x => (g x : ℂ)) ≤ r ^ 2)
    (h : C.controlled L f D B δ) :
    ‖tauA ((chain L).Uᴴ * A * (chain L).U * H) -
      ((∫ x, f ((chain L).T x) * g x ∂μ : ℝ) : ℂ)‖ ≤
      (r + (L.length : ℝ) * (3 * B ^ 2 * δ)) * (B + r) + B * r := by
  have hnorm : (∫ x, (f ∘ (chain L).T) x ^ 2 ∂μ) ≤ B ^ 2 := by
    have hf' : Continuous fun x => f x ^ 2 := hf.pow 2
    exact ((chain L).integral hf').trans_le hf₂
  have hq := (C.telescope L A hD hB hδ hf h).trans
    (add_le_add (C.normalizedHS_quant_error hf A hr ha) le_rfl)
  exact C.correlation_error (hf.comp (chain L).cont) hg _ H (by linarith) hr hnorm hg₂ hq hh

private lemma polynomial_cost {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (n : ℕ) :
    (B * δ ^ 3 + (n : ℝ) * (3 * B ^ 2 * δ)) * (B + B * δ ^ 3) + B * (B * δ ^ 3) ≤
      (3 + 6 * (n : ℝ)) * B ^ 3 * δ := by
  have h₀ : 0 ≤ B := by linarith
  have he : δ ^ 3 ≤ δ := by simpa using pow_le_pow_of_le_one hδ hδ₁ (show 1 ≤ 3 by decide)
  have hel := he.trans hδ₁
  calc
    _ ≤ (B * δ + (n : ℝ) * (3 * B ^ 2 * δ)) * (B + B * 1) + B * (B * δ) := by gcongr
    _ = 3 * B ^ 2 * δ + 6 * (n : ℝ) * B ^ 3 * δ := by ring
    _ ≤ 3 * B ^ 3 * δ + 6 * (n : ℝ) * B ^ 3 * δ := by
      have := pow_le_pow_right₀ hB (show 2 ≤ 3 by decide)
      gcongr
    _ = _ := by ring

/-- A power rate for arbitrarily many factors. Squared coherent errors
and squared displacements are on scale `1/N`. The radius for approximating
the remaining observables is `(N^(-1/6))²`. -/
theorem product_rate (L : List (Interchange ι X μ)) (A H : Matrix ι ι ℂ)
    {D : X × X → ℝ} (hD : Continuous D) {B N : ℝ} (hB : 1 ≤ B) (hN : 1 ≤ N)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf₂ : (∫ x, f x ^ 2 ∂μ) ≤ B ^ 2) (hg₂ : (∫ x, g x ^ 2 ∂μ) ≤ B ^ 2)
    (ha : C.errorSq A (fun x => (f x : ℂ)) ≤ B ^ 2 / N)
    (hh : C.errorSq H (fun x => (g x : ℂ)) ≤ B ^ 2 / N)
    (hs : ∀ pre J post, L = pre ++ J :: post →
      Approximable μ D B (N ^ (-(1 : ℝ) / 6)) (f ∘ (chain post).T))
    (hd : ∀ J ∈ L, C.displacement J D ≤ B / N) :
    ‖tauA ((chain L).Uᴴ * A * (chain L).U * H) -
      ((∫ x, f ((chain L).T x) * g x ∂μ : ℝ) : ℂ)‖ ≤
      (3 + 6 * (L.length : ℝ)) * B ^ 3 * N ^ (-(1 : ℝ) / 6) := by
  let δ := N ^ (-(1 : ℝ) / 6)
  have h₀ : 0 ≤ B := by linarith
  have hN₀ : 0 < N := by linarith
  have hδ : 0 < δ := Real.rpow_pos_of_pos hN₀ _
  have hδ₁ : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num)
  have he : δ ^ 6 = N⁻¹ := by
    unfold δ
    rw [← Real.rpow_mul_natCast hN₀.le, show -(1 : ℝ) / 6 * ↑(6 : ℕ) = -1 by norm_num,
      Real.rpow_neg_one]
  have hr : (B * δ ^ 3) ^ 2 = B ^ 2 / N := by
    rw [mul_pow, ← pow_mul, show 3 * 2 = 6 from rfl, he, div_eq_mul_inv]
  have h : C.controlled L f D B δ := by
    intro pre J post hL
    refine ⟨hs pre J post hL, ?_⟩
    rw [he, ← div_eq_mul_inv]
    exact hd J (by rw [hL]; simp)
  rw [← hr] at ha hh
  exact (C.product_correlation L A H hD hB hδ (by positivity) hf hg hf₂ hg₂ ha hh h).trans
    (polynomial_cost hB hδ.le hδ₁ _)

end Coherent
end Kpz.Profile
