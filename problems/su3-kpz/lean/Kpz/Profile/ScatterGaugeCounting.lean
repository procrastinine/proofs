import Kpz.Profile.ScatterGaugeSignal

/-!
# Counting terms that survive centring

With twice as many slots as free labels every surviving assignment
factors through a fixed set of half the slots. This bound also applies
when the coefficients impose arbitrary order restrictions.
-/

noncomputable section
open Finset

namespace Kpz.Profile.Gauge

variable {α ι : Type} {n : ℕ}

/-- A colour which occurs only once in a list of slots. -/
def Single (f : α → ι) := ∃ a, ∀ b, f b = f a → b = a

variable [Fintype α] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma image_twice_le {f : α → ι} (h : ¬ Single f) :
    2 * (univ.image f).card ≤ Fintype.card α := by
  have ht : Set.MapsTo f (univ : Finset α) (univ.image f) :=
    fun x _ => mem_image_of_mem _ (mem_univ x)
  calc
    _ = ∑ _ ∈ univ.image f, 2 := by simp [mul_comm]
    _ ≤ ∑ b ∈ univ.image f, #{a | f a = b} := by
      apply sum_le_sum
      intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      by_contra! h'
      have hu := card_le_one.mp (show #{i | f i = f a} ≤ 1 by omega)
      exact h ⟨a,fun i hi => hu _ (mem_filter.mpr ⟨mem_univ _,hi⟩) _
        (mem_filter.mpr ⟨ha,rfl⟩)⟩
    _ = _ := (card_eq_sum_card_fiberwise ht).symm.trans card_univ

def pad (b : ι → ℝ) : Option ι → ℝ
  | none => 1
  | some i => b i ^ 2

omit [Fintype ι] [DecidableEq ι] in
lemma pad_nonneg (b : ι → ℝ) (x : Option ι) : 0 ≤ pad b x := by
  cases x with
  | none => exact zero_le_one
  | some i => exact sq_nonneg _

omit [Fintype ι] in
lemma grouped {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (hu : ∀ i, b i ≤ 1)
    {f : α → ι} (h : ¬ Single f) :
    ∏ a, b (f a) ≤ ∏ i ∈ univ.image f, b i^2 := by
  rw [←prod_fiberwise_of_maps_to (g := f) (t := univ.image f)
    (fun _ ha => mem_image_of_mem _ ha)]
  refine prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => hb _) ?_
  intro i hi
  have he : (∏ a with f a = i, b (f a)) = ∏ _a : α with f _a = i, b i :=
    prod_congr rfl (fun a ha => congrArg b (mem_filter.mp ha).2)
  rw [he,prod_const]
  apply pow_le_pow_of_le_one (hb _) (hu _)
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  by_contra! h'
  have hf := card_le_one.mp (show #{j | f j = f a} ≤ 1 by omega)
  exact h ⟨a,fun j hj => hf _ (mem_filter.mpr ⟨mem_univ _,hj⟩) _
    (mem_filter.mpr ⟨ha,rfl⟩)⟩

omit [Fintype ι] in
lemma factors_through (hn : Fintype.card α = 2*n)
    {f : α → ι} (h : ¬ Single f) (b : ι → ℝ) :
    ∃ (g : α → Fin n) (r : Fin n → Option ι),
      (∀ a, r (g a) = some (f a)) ∧
      (∏ i ∈ univ.image f, b i^2) = ∏ j, pad b (r j) := by
  classical
  let s := univ.image f
  have hc : Fintype.card s ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    have := image_twice_le h
    unfold s
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let x : α → s := fun a => ⟨f a,mem_image_of_mem _ (mem_univ a)⟩
  let r : Fin n → Option ι := Function.extend e (fun j => some j.val) (fun _ => none)
  refine ⟨e ∘ x,r,fun a => e.injective.extend_apply _ _ (x a),?_⟩
  change (∏ i ∈ s, b i^2) = _
  rw [← prod_attach]
  refine Fintype.prod_of_injective e e.injective _ _ (fun i hi => ?_) (fun j => ?_)
  · rw [show r i = none from Function.extend_apply' _ _ _ hi]
    rfl
  rw [show r (e j) = some j.val from e.injective.extend_apply _ _ j]
  rfl

omit [DecidableEq ι] in
theorem sum_without_singles [DecidableEq α]
    (hn : Fintype.card α = 2*n) {A : ℝ} (ha : 0 ≤ A)
    {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (hu : ∀ i, b i ≤ 1)
    (w : (α → ι) → ℝ) (hz : ∀ f, Single f → w f = 0)
    (hw : ∀ f, w f ≤ A * ∏ a, b (f a)) :
    ∑ f, w f ≤ (n:ℝ)^(2*n) * (1+∑ i, b i^2)^n * A := by
  classical
  let Δ := (α → Fin n) × (Fin n → Option ι)
  let P : Δ → (α → ι) → Prop := fun z f => ∀ a, z.2 (z.1 a) = some (f a)
  let V : Δ → ℝ := fun z => A * ∏ i, pad b (z.2 i)
  have hv (z : Δ) : 0 ≤ V z := mul_nonneg ha (prod_nonneg fun _ _ => pad_nonneg _ _)
  have hl (f : α → ι) : w f ≤ ∑ z : Δ, if P z f then V z else 0 := by
    have hp (z : Δ) : (0:ℝ) ≤ if P z f then V z else 0 := by split;exact hv _;exact le_rfl
    by_cases hf : Single f
    · rw [hz f hf]
      exact sum_nonneg fun z _ => hp z
    obtain ⟨g,r,hgr,he⟩ := factors_through hn hf b
    refine le_trans ?_ (single_le_sum (f := fun z => if P z f then V z else 0)
      (fun z _ => hp z) (mem_univ ((g,r):Δ)))
    rw [ite_eq_left hgr]
    exact (hw f).trans (mul_le_mul_of_nonneg_left ((grouped hb hu hf).trans_eq he) ha)
  have hr (z : Δ) : (∑ f, if P z f then V z else 0) ≤ V z := by
    by_cases h : ∃ f, P z f
    · obtain ⟨f,hf⟩ := h
      rw [sum_eq_single f,ite_eq_left hf]
      · intro g _ hg
        exact ite_eq_right fun h' => hg (funext fun a => Option.some.inj
          ((h' a).symm.trans (hf a)))
      simp
    simp [show ∀ f, ¬ P z f from not_exists.mp h,hv]
  refine (sum_le_sum fun f _ => hl f).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun z _ => hr z).trans_eq ?_
  have hm : (∑ r : Fin n → Option ι, ∏ i, pad b (r i)) = (1 + ∑ i, b i^2)^n := by
    simpa [Fintype.sum_option,pad] using
      (Fintype.prod_sum (fun _ : Fin n => pad b)).symm
  unfold Δ V
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,hm,Finset.sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,hn,Nat.cast_pow]
  ring

end Kpz.Profile.Gauge
