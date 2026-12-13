import Kpz.Profile.ScatterGaugeCenter

/-!
# A fourth moment bound for sums of spin words

The weights may depend on every index of a word. Multilinearity in
the spin entries is enough to apply the cancellation to four copies.
-/

noncomputable section
set_option linter.unusedSectionVars false
open MeasureTheory Finset
namespace Kpz.Profile.Gauge

variable {α ι Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {X : ι → Ω → E} {b : ι → ℝ} {B : ℝ}

abbrev Form (α E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ContinuousMultilinearMap ℝ (fun _ : α => E) V

variable [Fintype α] [DecidableEq α]

def quartic (W : (α → ι) → Form α E ℝ) (f : Fin 4 × α → ι)
    (x : Fin 4 × α → E) := ∏ j, W (fun i => f (j,i)) (fun i => x (j,i))

lemma quartic_continuous (W : (α → ι) → Form α E ℝ) (f : Fin 4 × α → ι) :
    Continuous (quartic W f) := by
  exact continuous_finsetProd _ fun j _ => (W (fun i => f (j,i))).cont.comp
    (continuous_pi fun i => continuous_apply (j,i))

lemma quartic_linear (W : (α → ι) → Form α E ℝ) (f : Fin 4 × α → ι)
    (a : Fin 4 × α) (x : Fin 4 × α → E) :
    ∃ T : E →L[ℝ] ℝ, ∀ z, quartic W f (Function.update x a z) = T z := by
  obtain ⟨j,i⟩ := a
  let C := ∏ k ∈ univ.erase j, W (fun l => f (k,l)) (fun l => x (k,l))
  let A := (W (fun l => f (j,l))).toContinuousLinearMap (fun l => x (j,l)) i
  refine ⟨C • A, fun z => ?_⟩
  rw [quartic,← mul_prod_erase _ _ (mem_univ j),smul_apply,smul_eq_mul,mul_comm]
  congr 1
  · refine prod_congr rfl (fun k hk => ?_)
    have he : k ≠ j := (mem_erase.mp hk).1
    simp [Function.update_of_ne,he]
  · rw [show A z = W (fun l => f (j,l)) (Function.update (fun l => x (j,l)) i z)
      from rfl]
    congr 1
    funext l
    by_cases hl : l = i <;> simp [hl,Function.update]

lemma quartic_bound (W : (α → ι) → Form α E ℝ)
    (hW : ∀ f, ‖W f‖ ≤ B) (hB : 0 ≤ B) (f : Fin 4 × α → ι)
    {x : Fin 4 × α → E} (hx : ∀ a, ‖x a‖ ≤ b (f a)) :
    ‖quartic W f x‖ ≤ B^4 * ∏ a, b (f a) := by
  unfold quartic
  rw [norm_prod]
  have h (j : Fin 4) :
      ‖W (fun i => f (j,i)) (fun i => x (j,i))‖ ≤ B * ∏ i, b (f (j,i)) := by
    apply ((W _).le_opNorm _).trans
    exact mul_le_mul (hW _) (prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => hx (j,i))) (by positivity) hB
  simpa only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Fintype.prod_prod_type] using prod_le_prod₀ (s := (univ : Finset (Fin 4))) (fun j _ => norm_nonneg _)
    (fun j _ => h j)

variable [Fintype ι] [Nonempty ι]

theorem Spins.fourth (h : Spins μ X b) (hb : ∀ i, 0 ≤ b i) (hu : ∀ i, b i ≤ 1) (hB : 0 ≤ B)
    (W : (α → ι) → Form α E ℝ) (hW : ∀ f, ‖W f‖ ≤ B) :
    let n := Fintype.card α
    (∫ z, (∑ f : α → ι, W f (fun a => X (f a) z))^4 ∂μ) ≤
      ((2:ℝ)*n)^(4*n) * (1+∑ i, b i^2)^(2*n) * B^4 := by
  intro n
  let Z (f : Fin 4 × α → ι) (z : Ω) := quartic W f (fun a => X (f a) z)
  have hZ (f : Fin 4 × α → ι) (z : Ω) : ‖Z f z‖ ≤ B^4 * ∏ a, b (f a) :=
    quartic_bound W hW hB f (fun _ => h.bound _ _)
  have hmeas (f : Fin 4 × α → ι) : Measurable (Z f) :=
    (quartic_continuous W f).measurable.comp (measurable_pi_iff.mpr fun a => h.measurable (f a))
  have hi (f : Fin 4 × α → ι) : Integrable (Z f) μ :=
    (integrable_const _).mono' (hmeas f).aestronglyMeasurable (.of_forall (hZ f))
  have he (z : Ω) : (∑ f : α → ι, W f (fun a => X (f a) z))^4 = ∑ f, Z f z := by
    let A := fun f : α → ι => W f (fun a => X (f a) z)
    calc
      _ = ∏ _ : Fin 4, ∑ f, A f := by simp [A]
      _ = ∑ g : Fin 4 → α → ι, ∏ j, A (g j) := Fintype.prod_sum _
      _ = _ := (Equiv.curry (Fin 4) α ι).sum_comp (fun g => ∏ j, A (g j)) |>.symm
  simp_rw [he]
  rw [integral_finsetSum _ fun f _ => hi f]
  have hc : Fintype.card (Fin 4 × α) = 2 * (2*n) := by simp [n];ring
  have hv (f : Fin 4 × α → ι) (hf : Single f) : ∫ z, Z f z ∂μ = 0 :=
    h.vanish hf _ (quartic_continuous W f) (quartic_linear W f)
  have ht (f : Fin 4 × α → ι) : ∫ z, Z f z ∂μ ≤ B^4 * ∏ a, b (f a) := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le (integrable_const _) (.of_forall (hZ f))).trans_eq
      (by simp)
  simpa only [Nat.cast_mul,Nat.cast_ofNat,show 2*(2*n)=4*n by ring] using
    sum_without_singles hc (by positivity : 0 ≤ B^4) hb hu (fun f => ∫ z, Z f z ∂μ) hv ht

end Kpz.Profile.Gauge
