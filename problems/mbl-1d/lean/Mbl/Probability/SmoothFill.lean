module

public import Mbl.Probability.Creation
public import Mbl.Probability.SmoothState

/-!
# Smooth states for sums of selected levels

An occupation pattern can be followed through coincidences in the
many-body spectrum. Only its selected one-particle levels need to be
simple. We construct the local vector by applying the corresponding
creation operators to a fixed vacuum.
-/

@[expose] public section
noncomputable section

open Filter Finset Matrix
open scoped Topology ContDiff Matrix.Norms.L2Operator

namespace Mbl.Probability

open Mbl.Localization

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {x : E} {n : ℕ∞ω}

lemma State.orthogonal {A : Matrix ι ι ℂ} (p q : State A) (hA : A.IsHermitian)
    (hne : p.energy ≠ q.energy) : star p.vec ⬝ᵥ q.vec = 0 := by
  have h := (p.elem_left hA q.vec).symm.trans (q.elem_right p.vec)
  have hz := sub_eq_zero.mpr h
  rw [← sub_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne hne))

variable [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (G : CAR ι (Matrix κ κ ℂ)) {v₀ : κ → ℂ}

lemma create_contDiffAt {u : E → ι → ℂ} {v : E → κ → ℂ}
    (hu : ∀ i, ContDiffAt ℝ n (fun y => u y i) x)
    (hv : ∀ i, ContDiffAt ℝ n (fun y => v y i) x) (i : κ) :
    ContDiffAt ℝ n (fun y => (G.create (u y) *ᵥ v y) i) x := by
  simp only [CAR.create, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

private lemma fill_subsets {A : E → Matrix ι ι ℂ} {f : E → ι → ℝ} {T : Finset ι}
    {u : ι → E → ι → ℂ}
    (h₀ : G.Vacuum v₀)
    (hc : ∀ a ∈ T, ∀ i, ContDiffAt ℝ n (fun y => u a y i) x)
    (hu : ∀ a ∈ T, ∀ᶠ y in 𝓝 x, star (u a y) ⬝ᵥ u a y = 1)
    (he : ∀ a ∈ T, ∀ y, A y *ᵥ u a y = (f y a : ℂ) • u a y)
    (ho : ∀ a ∈ T, ∀ b ∈ T, b ≠ a → ∀ᶠ y in 𝓝 x, star (u b y) ⬝ᵥ u a y = 0)
    (S : Finset ι) (hs : S ⊆ T) :
    ∃ v : E → κ → ℂ, (∀ i, ContDiffAt ℝ n (fun y => v y i) x) ∧
      (∀ y, G.complexLift (A y) *ᵥ v y = ((∑ a ∈ S, f y a : ℝ) : ℂ) • v y) ∧
      ∀ᶠ y in 𝓝 x, star (v y) ⬝ᵥ v y = 1 ∧
        ∀ b ∈ T, b ∉ S → star (G.create (u b y)) *ᵥ v y = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => v₀, fun _ => contDiffAt_const, fun y => ?_,
      Eventually.of_forall fun y => ⟨h₀.unit, fun b _ _ => G.vacuum_create h₀ _⟩⟩
    simp [G.vacuum_energy h₀]
  | @insert a S ha ih =>
    obtain ⟨v,hv,hg,hp⟩ := ih (Subset.trans (subset_insert _ _) hs)
    have hat := hs (mem_insert_self _ _)
    refine ⟨fun y => G.create (u a y) *ᵥ v y, create_contDiffAt G (hc a hat) hv, ?_, ?_⟩
    · intro y
      rw [sum_insert ha]
      exact G.create_energy (he a hat y) (hg y)
    have hh : ∀ᶠ y in 𝓝 x, ∀ b ∈ T, b ≠ a → star (u b y) ⬝ᵥ u a y = 0 := by
      refine T.eventually_all.mpr fun b hb => ?_
      by_cases hba : b = a
      · simp [hba]
      · exact (ho a hat b hb hba).mono fun _ h _ => h
    filter_upwards [hp, hu a hat, hh] with y h hy ho'
    refine ⟨G.create_unit hy h.1 (h.2 a hat ha), ?_⟩
    intro b hb hbs
    rw [mem_insert, not_or] at hbs
    exact G.create_empty (ho' b hb hbs.1) (h.2 b hb hbs.2)

theorem HasLevels.smooth_fill [CompleteSpace E] {A : E → Matrix ι ι ℂ} {f : E → ι → ℝ}
    (h₀ : G.Vacuum v₀) (h : ∀ y, HasLevels (A y) (f y))
    (ha : ∀ i j, ContDiffAt ℝ n (fun y => A y i j) x) (hn : n ≠ 0) (T : Finset ι)
    (hf : ∀ a ∈ T, ContinuousAt (fun y => f y a) x)
    (hs : ∀ a ∈ T, ∀ b, b ≠ a → f x b ≠ f x a) :
    ContDiffAt ℝ n (fun y => ∑ a ∈ T, f y a) x ∧
    ∃ v : E → κ → ℂ, (∀ i, ContDiffAt ℝ n (fun y => v y i) x) ∧
      (∀ᶠ y in 𝓝 x, star (v y) ⬝ᵥ v y = 1) ∧
      ∀ y, G.complexLift (A y) *ᵥ v y = ((∑ a ∈ T, f y a : ℝ) : ℂ) • v y := by
  have H := fun a (ha' : a ∈ T) => smooth_state h ha hn a (hf a ha') (hs a ha')
  refine ⟨ContDiffAt.sum (fun a ha' => (H a ha').1), ?_⟩
  choose! u hc hu he using fun a ha' => (H a ha').2
  have ho (a : ι) (ha' : a ∈ T) (b : ι) (hb : b ∈ T) (hba : b ≠ a) :
      ∀ᶠ y in 𝓝 x, star (u b y) ⬝ᵥ u a y = 0 := by
    have hne := ((hf b hb).sub (hf a ha')).eventually_ne
      (sub_ne_zero.mpr (hs a ha' b hba))
    filter_upwards [hu a ha', hu b hb, hne] with y ha₁ hb₁ hne'
    let p : State (A y) := ⟨f y a,u a y,ha₁,he a ha' y⟩
    let q : State (A y) := ⟨f y b,u b y,hb₁,he b hb y⟩
    exact q.orthogonal p (h y).hermitian (sub_ne_zero.mp hne')
  obtain ⟨v,hv,hg,hp⟩ := fill_subsets G h₀ hc hu he ho T (Subset.refl _)
  exact ⟨v,hv,hp.mono fun _ hp' => hp'.1,hg⟩

end Mbl.Probability
