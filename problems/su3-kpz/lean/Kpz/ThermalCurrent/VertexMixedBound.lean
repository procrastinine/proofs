import Kpz.ThermalCurrent.VertexEvent

/-!
# A bound for a complete sweep with a free prefix

Process the sparse part from the right, applying each requested
projection as soon as its site has been processed. As soon as the
last marked site is reached, all earlier gates may be retained.
Their joint conjugation is contractive regardless of their number.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Sparse

variable {R : Gate α d} {E S U : Finset (Fin n)} {i : Fin n}
    {X : Obs d n} {Y : Joint α d n}

variable {D M : ℝ}


variable [NeZero d] [Nonempty α] {g r μ : ℝ} {F B : Finset (Fin n)} {m : ℕ}

/-- The local induction only needs a norm estimate, the initial
spin-free input and a bound for each requested site event. -/
structure LocalRules (R : Gate α d) (g r : ℝ) where
  test : ∀ n : ℕ, ℝ → ℝ → Joint α d n → Prop
  radius : 0 ≤ g
  rate : 0 ≤ r
  norm : ∀ {n D M} {Y : Joint α d n}, test n D M Y → ‖Y‖ ≤ M
  spin : ∀ {n} (X : Obs d n), test n 0 ‖X‖ (siteHom α _ X)
  transfer : ∀ {n D M μ} {Y : Joint α d n} {F S U : Finset (Fin n)},
    test n D M Y → F ⊆ S → U ⊆ S → S ⊆ F ∪ U →
    (∀ j ∈ F, (SU α j).Comm Y) → ∀ i : Fin n, r*(D+g) ≤ μ →
    test n (D+g) (μ^weight F U i * M) (event R S U i Y)

def Rules.localRules (hr : Rules R A g r) : LocalRules R g r where
  test n := Regular (gen A d n)
  radius := hr.radius
  rate := hr.rate
  norm h := h.norm
  spin := Regular.spin A
  transfer h := regular_event hr h

theorem empty_bound (R : Gate α d) (B E : Finset (Fin n))
    (hy : ‖Y‖ ≤ M) (hS : S = ∅) (hf : F ⊆ S) (hu : U ⊆ S) (μ : ℝ) :
    ‖traceJoint U (mixed (B ∪ E) S (pass R) Y)‖ ≤ μ^(F.card+U.card) * M := by
  subst S
  have h₁ : F = ∅ := subset_empty.mp hf
  have h₂ : U = ∅ := subset_empty.mp hu
  rw [h₁,h₂,mixed_empty,traceJoint_empty,card_empty,add_zero,pow_zero,one_mul]
  exact (pass_bound _ _ _).trans hy

theorem LocalRules.projected (hr : LocalRules R g r) (hy : hr.test n D M Y)
    (hb : ∀ i ∈ B, ∀ j ∈ S, i < j) (he : Disjoint E S)
    (hf : F ⊆ S) (hu : U ⊆ S) (hc : S ⊆ F ∪ U)
    (hY : ∀ j ∈ F, (SU α j).Comm Y)
    (hsize : (E ∪ S).card ≤ m) (hμ : r * (D + m*g) ≤ μ) :
    ‖traceJoint U (mixed (B ∪ E) S (pass R) Y)‖ ≤ μ^(F.card+U.card) * M := by
  induction m generalizing S E F U D M Y with
  | zero =>
    have hs := card_eq_zero.mp (Nat.eq_zero_of_le_zero hsize)
    have hS : S ⊆ ∅ := by rw [← hs]; exact subset_union_right
    exact empty_bound _ _ _ (hr.norm hy) (subset_empty.mp hS) hf hu μ
  | succ m ih =>
    by_cases hs : S = ∅
    · exact empty_bound _ _ _ (hr.norm hy) hs hf hu μ
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hs
    have hn : (E ∪ S).Nonempty := ⟨j,mem_union_right _ hj⟩
    let i := (E ∪ S).max' hn
    have hi : i ∈ E ∪ S := max'_mem _ _
    have hm : ∀ a ∈ E ∪ S, a ≤ i := fun a ha => le_max' _ _ ha
    have hb' : ∀ a ∈ B, a < i := fun a ha => (hb a ha j hj).trans_le (hm _ (mem_union_right _ hj))
    have hs' : (E.erase i ∪ S.erase i).card ≤ m := by
      rw [show E.erase i ∪ S.erase i = (E ∪ S).erase i by ext; simp; grind]
      have := card_erase_add_one hi
      omega
    have hh : r * (D+g + m*g) ≤ μ := by
      rw [Nat.cast_succ] at hμ
      exact le_trans (le_of_eq (by ring)) hμ
    have hg := hr.radius
    have hμ' : r * (D+g) ≤ μ :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity : 0 ≤ (m:ℝ)*g))
        hr.rate).trans hh
    have hy' := hr.transfer hy hf hu hc hY i hμ'
    have hy'' : ∀ a ∈ F.erase i, (SU α a).Comm (event R S U i Y) := by
      intro a ha
      exact event_comm _ _ _ (mem_erase.mp ha).1 (hY _ (mem_erase.mp ha).2)
    have hc' : S.erase i ⊆ F.erase i ∪ U.erase i := by
      intro a ha
      obtain ⟨hne,ha'⟩ := mem_erase.mp ha
      rcases mem_union.mp (hc ha') with h | h
      · exact mem_union_left _ (mem_erase.mpr ⟨hne,h⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨hne,h⟩)
    rw [step_event R he hu hi hb' hm]
    refine (ih hy' (fun a ha b hb' => hb a ha b (mem_of_mem_erase hb'))
      (he.mono (erase_subset _ _) (erase_subset _ _)) (erase_subset_erase i hf)
      (erase_subset_erase i hu) hc' hy'' hs' hh).trans_eq ?_
    rw [← mul_assoc,← pow_add,weight_card]


theorem LocalRules.mixed_bound (hr : LocalRules R g r)
    (hb : ∀ i ∈ B, ∀ j ∈ S, i < j) (he : Disjoint E S)
    (hf : F ⊆ S) (hu : U ⊆ S) (hc : S ⊆ F ∪ U)
    (hX : ∀ j ∈ F, (siteMU j).Comm X)
    (hsize : (E ∪ S).card ≤ m) (hμ : r * (m*g) ≤ μ) :
    ‖traceSites U (mixed (B ∪ E) S (sweep R) X)‖ ≤ μ^(F.card+U.card) * ‖X‖ := by
  rw [mixed_sweep,traceSites_ptrA]
  refine (norm_ptrA _).trans (hr.projected (hr.spin X) hb he hf hu hc
    (fun j hj => Gate.SU_comm_siteHom (hX j hj)) hsize ?_)
  rwa [zero_add]

end Sparse
end Kpz.ThermalCurrent
