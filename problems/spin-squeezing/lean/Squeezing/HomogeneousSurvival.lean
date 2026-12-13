module

public import Squeezing.HomogeneousRelation

@[expose] public section

/-!
# A common conserved quantity along an analytic family

The conserved observable can be any fixed Hermitian operator. Given a
spectral relation at a generic point, the coefficient sum and the
combination of the conserved eigenvalues can be reproduced at the
specified limit point. Entrywise convergence of eigenvectors is unnecessary.
-/

noncomputable section
namespace Squeezing.Homogeneous
open Filter ChainOperators
open scoped Topology InnerProductSpace

theorem generic_forall {α : Type*} [Countable α] {p : ℝ → α → Prop}
    (h : ∀ a, ∀ᶠ x in cocountable, p x a) : ∀ᶠ x in cocountable, ∀ a, p x a := by
  have hh (a : α) : ({x | p x a}ᶜ : Set ℝ).Countable := mem_cocountable.mp (h a)
  rw [eventually_iff,mem_cocountable]
  apply (Set.countable_iUnion hh).mono
  simp [Set.subset_def]

namespace Relations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {A : ℝ → Op N} {G T : Op N} {s : Set ℝ}
    {b : OrthonormalBasis ι ℂ (Space N)} {E F : ι → ℝ}

def Carried (E F e f : ι → ℝ) : Prop :=
  ∀ n : ι → ℤ, dot n e = 0 →
    ∃ m : ι → ℤ, (∑ i, m i) = ∑ i, n i ∧ dot m E = 0 ∧ dot m F = dot n f

omit [DecidableEq ι] in
theorem Carried.relative {e f : ι → ℝ} (h : Carried E F e f) (hr : RelativeSpans E F) :
    RelativeSpans e f := by
  intro n hn he
  obtain ⟨m,hm,he',hf⟩ := h n he
  exact hf.symm.trans (hr m (hm.trans hn) he')

omit [DecidableEq ι] in
theorem Carried.absolute {e f : ι → ℝ} (h : Carried E F e f) (hr : Spans E F) :
    Spans e f := by
  intro n he
  obtain ⟨m,_,he',hf⟩ := h n he
  exact hf.symm.trans (hr m he')

omit [DecidableEq ι] in
/-- For generic parameters, every integer relation has a counterpart at any
one chosen limit point, with the same coefficient sum and target phase sum. -/
theorem survival (hs : IsPreconnected s) (ha : AnalyticOnNhd ℝ A s)
    (ht : T ∈ closure (A '' s)) (he : ∀ i, T (b i) = (E i:ℂ) • b i)
    (hf : ∀ i, G (b i) = (F i:ℂ) • b i) :
    ∀ᶠ x in cocountable, x ∈ s →
      ∀ (d : OrthonormalBasis ι ℂ (Space N)) (e f : ι → ℝ),
        (∀ i, A x (d i) = (e i:ℂ) • d i) →
        (∀ i, G (d i) = (f i:ℂ) • d i) → Carried E F e f := by
  classical
  have ha' : AnalyticOnNhd ℝ (fun t => marked (A t) G) s :=
    ha.add analyticOnNhd_const
  have ht' : marked T G ∈ closure ((fun t => marked (A t) G) '' s) := by
    have hc : Continuous (fun B => marked B G) := continuous_id.add continuous_const
    have h := image_closure_subset_closure_image hc (Set.mem_image_of_mem _ ht)
    rwa [Set.image_image] at h
  have hp : ∀ᶠ x in cocountable, ∀ (n : ι → ℤ) (k : ι → ι),
      x ∈ s →
      (∀ m : ι → ℤ, (∑ i, m i) = ∑ i, n i → dot m E = 0 → dot m F ≠ dot n (F ∘ k)) →
        probe b n (Complex.I*(dot n (F ∘ k):ℂ)) (marked (A x) G) ≠ 0 := by
    refine generic_forall fun n => generic_forall fun k => ?_
    by_cases hn : ∀ m : ι → ℤ, (∑ i, m i) = ∑ i, n i → dot m E = 0 → dot m F ≠ dot n (F ∘ k)
    · filter_upwards [transport b hs ha' ht' n _ (signal_nonzero b n _ he hf hn)] with x hx
      exact fun h _ => hx h
    exact Eventually.of_forall fun _ _ h => (hn h).elim
  filter_upwards [hp] with x hx
  intro hx' d e f hd hg n hn
  obtain ⟨k,rfl⟩ := labels hf hg
  by_contra! h
  exact hx n k hx' h (signal_zero b n hd hg hn)

end Relations

end Squeezing.Homogeneous
