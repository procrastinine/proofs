module

public import Quench.FK.Disclosure

/-!
# The cost of a wire at a distant cut

One term comes from the change in the edge law. Its size is bounded by
the connection probability before identification. With the edge states
held fixed, the other term is supported on records in which both ends of
the wire reach the cut. These two bounds persist for a representation by
ordered differences on arbitrary signed tests.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Preparation Boundary
variable {V W E I : Type*}

def changed [Preorder I] (p : Change I) : ℝ := if p.1.1 = p.1.2 then 0 else 1

theorem changed_nonneg [Preorder I] (p : Change I) : 0 ≤ changed p := by
  unfold changed
  split <;> simp

theorem changed_diff [Preorder I] (f : I → ℝ) (p : Change I) :
    changed p * diff f p = diff f p := by
  unfold changed diff
  split
  · rename_i h
    simp [h]
  · simp

namespace Model

variable [Finite V] [Fintype E] (P : Model V E) (r : Setoid V) (T : Finset E)

theorem merge_coupling (a : V × V) :
    ∃ μ : Law (Change (Finset E)), ∀ f : Finset E → ℝ,
      P.mean (r ⊔ wire a) T f - P.mean r T f =
      (P.q - 1) * P.prob r T a / P.factor r T a * Preparation.mean μ (diff f) := by
  obtain ⟨A⟩ := P.same.tilt_coupling T (le_refl r)
    (u := P.connect r a) (fun ω => (linked_mem _ _).1) (P.connect_mono r a)
  refine ⟨A.joint, fun f => ?_⟩
  rw [merge_response]
  unfold diff cov prob
  rw [Law.mean_sub, A.lower, ← A.tilted]
  ring

variable [Preorder I] [Fintype I]

theorem merge_projection (a : V × V) (π τ : Finset E → I)
    (hle : ∀ ω, π ω ≤ τ ω) (ht : Monotone τ) :
    ∃ K : Change I → ℝ, (∀ p, 0 ≤ K p) ∧
      (∑ p, K p) =
        P.mean r T (fun ω => if π ω = τ ω then 0 else 1) +
        (P.q - 1) * P.prob r T a / P.factor r T a ∧
      ∀ f : I → ℝ, eval K (diff f) = P.mean (r ⊔ wire a) T (fun ω => f (τ ω)) -
        P.mean r T (fun ω => f (π ω)) := by
  obtain ⟨μ,hm⟩ := P.merge_coupling r T a
  let L : Law (Change I) := (P.law r T).push (fun ω => ⟨(π ω, τ ω), hle ω⟩)
  let U : Law (Change I) := μ.push (fun z => ⟨(τ z.1.1, τ z.1.2), ht z.2⟩)
  let c := (P.q - 1) * P.prob r T a / P.factor r T a
  have hc : 0 ≤ c :=
    div_nonneg (mul_nonneg P.qm_nonneg (P.prob_mem r T a).1) (P.factor_pos r T a).le
  have hL (G : Change I → ℝ) : Preparation.mean L G =
      P.mean r T (fun ω => G ⟨(π ω, τ ω), hle ω⟩) :=
    (Law.mean_push _ _ _).trans (P.mean_law r T (fun ω => G ⟨(π ω, τ ω), hle ω⟩))
  refine ⟨fun p => L.weight p * changed p + c * U.weight p,
    fun p => add_nonneg (mul_nonneg (L.nonneg p) (changed_nonneg p)) (mul_nonneg hc (U.nonneg p)),
    ?_, ?_⟩
  · rw [sum_add_distrib, ← mul_sum, U.total, mul_one]
    exact congrArg (· + c) (hL changed)
  · intro f
    have hsum : eval (fun p => L.weight p * changed p + c * U.weight p) (diff f) =
        Preparation.mean L (diff f) + c * Preparation.mean U (diff f) := by
      simp only [eval, Preparation.mean, add_mul, sum_add_distrib, mul_assoc, changed_diff, mul_sum]
    rw [hsum, hL, show Preparation.mean U (diff f) =
      Preparation.mean μ (diff (fun ω => f (τ ω))) from Law.mean_push _ _ _,
      ← hm (fun ω => f (τ ω))]
    dsimp only [diff]
    rw [mean_sub]
    ring

end Model

def bothReach (v : W → V) (s : Setoid V) (a : V × V) : ℝ :=
  if (∃ x, s (v x) a.1) ∧ (∃ y, s (v y) a.2) then 1 else 0

theorem change_needs_arms (v : W → V) (s : Setoid V) (a : V × V) :
    (if s.comap v = (s ⊔ wire a).comap v then (0 : ℝ) else 1) ≤ bothReach v s a := by
  unfold bothReach
  by_cases hn : (∃ x, s (v x) a.1) ∧ (∃ y, s (v y) a.2)
  · rw [ite_eq_left hn]
    split <;> simp
  · have he : s.comap v = (s ⊔ wire a).comap v := by
      apply Setoid.ext
      intro x y
      change s (v x) (v y) ↔ (s ⊔ wire a) (v x) (v y)
      rw [after_wire s a (v x,v y)]
      refine ⟨Or.inl, ?_⟩
      rintro (h | ⟨h,k⟩ | ⟨h,k⟩)
      · exact h
      · exact (hn ⟨⟨x,h⟩,⟨y,k⟩⟩).elim
      · exact (hn ⟨⟨y,k⟩,⟨x,h⟩⟩).elim
    simp [he, hn]

theorem Model.remote [Finite V] [Finite W] [Fintype E] [DecidableEq E]
    (P : Model V E) (r : Setoid V) (T B : Finset E) (a : V × V) (v : W → V) :
    ∃ K : Change (Setoid W) → ℝ, (∀ p, 0 ≤ K p) ∧
      (∑ p, K p) ≤ P.mean r T (fun ω => bothReach v (P.record r B ω) a) +
        (P.q - 1) * P.prob r T a ∧
      ∀ f : Setoid W → ℝ, eval K (diff f) =
        P.mean (r ⊔ wire a) T (fun ω => f ((P.record (r ⊔ wire a) B ω).comap v)) -
          P.mean r T (fun ω => f ((P.record r B ω).comap v)) := by
  obtain ⟨K,hK,hm,hf⟩ := P.merge_projection r T a
    (fun ω => (P.record r B ω).comap v) (fun ω => (P.record (r ⊔ wire a) B ω).comap v)
    (fun _ => Setoid.comap_monotone v (P.record_order le_sup_left B le_rfl))
    (fun _ _ h => Setoid.comap_monotone v (P.record_order le_rfl B h))
  refine ⟨K,hK,hm.le.trans (add_le_add (P.mean_mono r T ?_)
    (div_le_self (mul_nonneg P.qm_nonneg (P.prob_mem r T a).1) (P.factor_one r T a))),hf⟩
  intro ω _
  rw [show P.record (r ⊔ wire a) B ω = P.record r B ω ⊔ wire a from sup_right_comm _ _ _]
  exact change_needs_arms _ _ _

end Quench.FK
