import Gacs.MaskUniform

/-!
# A polynomial chance of leaving the input colours unchanged

Regard a word as a vector of answers to all queries of length at most `k`.
Carathéodory's theorem compresses the uniform law while retaining every
one of these answers. Translate the largest atom to the zero word.
-/

noncomputable section
open Finset

namespace Gacs.Feedback.Mask

variable {X G : Type} [Fintype X] [Fintype G] [DecidableEq X] [DecidableEq G]
    [AddCommGroup G]

abbrev Query (X G : Type) (k : ℕ) := Fin k → Option (X × G)

def replies (k : ℕ) (x : X → G) (s : Query X G k) : ℝ :=
  if ∀ i u g, s i = some (u,g) → x u = g then 1 else 0

def fair (G : Type) [Fintype G] (_x : X → G) : ℝ :=
  ∏ _ : X, (Fintype.card G : ℝ)⁻¹

omit [DecidableEq G] in
theorem fair_sum : ∑ x : X → G, fair G x = 1 := by
  have h : (Fintype.card G : ℝ) ≠ 0 := by positivity
  unfold fair
  rw [← Fintype.prod_sum (fun (_ : X) (_ : G) => (Fintype.card G : ℝ)⁻¹)]
  simp [h]

theorem fair_uniform (k : ℕ) : Uniform k (fair (X := X) G) id := by
  intro T _ z
  let w (u : X) (b : G) :=
    (Fintype.card G : ℝ)⁻¹ * (if u ∈ T → b = z u then (1:ℝ) else 0)
  have hf (x : X → G) : fair G x * ask T (id x) z = ∏ u, w u (x u) := by
    unfold fair w
    rw [prod_mul_distrib]
    congr 1
    by_cases h : ∀ u ∈ T, x u = z u
    · rw [prod_eq_one (fun u _ => ite_eq_left (h u))]
      simp only [ask, id_eq, ite_eq_left h]
    · simp only [ask, id_eq, ite_eq_right h]
      push Not at h
      obtain ⟨u, hu, hn⟩ := h
      exact (prod_eq_zero (mem_univ u) (ite_eq_right (fun p => hn (p hu)))).symm
  simp_rw [hf]
  rw [← Fintype.prod_sum w]
  have hs (u : X) : ∑ b, w u b =
      if u ∈ T then (Fintype.card G : ℝ)⁻¹ else 1 := by
    have hc : (Fintype.card G : ℝ) ≠ 0 := by positivity
    by_cases h : u ∈ T <;> simp [w, h, hc]
  simp_rw [hs]
  rw [← prod_filter, filter_mem_eq_inter, univ_inter, prod_const]
  rfl


omit [AddCommGroup G] in
theorem query {k : ℕ} (T : Finset X) (hk : T.card ≤ k) (z : X → G) :
    ∃ s : Query X G k, ∀ x : X → G, replies k x s = ask T x z := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := ↥T) (β := Fin k) (by simpa using hk)
  let s : Query X G k := fun i => if h : ∃ u, e u = i then
    some (h.choose.val, z h.choose.val) else none
  refine ⟨s, fun x => ?_⟩
  have eq : (∀ i u g, s i = some (u,g) → x u = g) ↔ ∀ u ∈ T, x u = z u := by
    constructor
    · intro h u hu
      apply h (e ⟨u,hu⟩)
      have he : ∃ w, e w = e ⟨u,hu⟩ := ⟨_, rfl⟩
      unfold s
      rw [dite_eq_left he, e.injective he.choose_spec]
    · intro h i u g hi
      unfold s at hi
      split at hi
      · rename_i he
        cases hi
        exact h _ he.choose.property
      · cases hi
  unfold replies ask
  split_ifs with h₁ h₂ h₂ <;> first | rfl | exact (h₂ (eq.mp h₁)).elim | exact (h₁ (eq.mpr h₂)).elim

/-- An explicit bound on a nonzero atom of the common mask law.
The number of possible seeds and the reciprocal of the atom probability
are bounded by the same polynomial in the number of colour positions. -/
theorem small_source (k : ℕ) :
    ∃ (A : Type) (_ : Fintype A) (p : A → ℝ) (x : A → X → G) (z : A),
      (∀ a, 0 < p a) ∧ (∑ a, p a = 1) ∧ Uniform k p x ∧ x z = 0 ∧
      Fintype.card A ≤ (Fintype.card X * Fintype.card G + 1)^k + 1 ∧
      1 ≤ (((Fintype.card X : ℝ) * Fintype.card G + 1)^k + 1) * p z := by
  classical
  let R := replies (X := X) (G := G) k
  let μ := ∑ x : X → G, fair G x • R x
  have hμ : μ ∈ convexHull ℝ (Set.range R) := by
    apply (convex_convexHull ℝ _).sum_mem (t := univ) (w := fair G) (z := R)
    · intro x _
      unfold fair
      positivity
    · exact fair_sum
    · intro x _
      exact subset_convexHull ℝ _ (Set.mem_range_self x)
  obtain ⟨A,hA,Y,p,hy,ha,hp,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull hμ
  have hc : Fintype.card A ≤ (Fintype.card X * Fintype.card G + 1)^k + 1 := by
    have hv := (vectorSpan ℝ (Set.range Y)).finrank_le
    rw [Module.finrank_pi] at hv
    have hz := ha.card_le_finrank_succ.trans (Nat.add_le_add_right hv 1)
    simpa [Query, Fintype.card_fun] using hz
  have hf : ∀ a, ∃ x, R x = Y a := fun a => hy (Set.mem_range_self a)
  choose y hy' using hf
  have hu : Uniform k p y := by
    intro T ht u
    obtain ⟨s, hq⟩ := query T ht u
    have hz := congrFun he s
    unfold μ at hz
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hz
    simp_rw [← hy', R, hq] at hz
    exact hz.trans (fair_uniform k T ht u)
  have hn : (univ : Finset A).Nonempty := by
    by_contra! h
    rw [h, sum_empty] at hs
    norm_num at hs
  obtain ⟨z,_,hz⟩ := exists_max_image univ p hn
  refine ⟨A,hA,p,(fun a => y a + -y z),z,hp,hs,?_,by simp,hc,?_⟩
  · exact fun T ht u => shifted hu T ht (-y z) u
  · have hz' := sum_le_card_nsmul univ p (p z) hz
    rw [hs, card_univ, nsmul_eq_mul] at hz'
    refine hz'.trans (mul_le_mul_of_nonneg_right ?_ (hp z).le)
    exact_mod_cast hc

end Gacs.Feedback.Mask
