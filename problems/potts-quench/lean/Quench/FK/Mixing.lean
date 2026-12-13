module

public import Quench.FK.PartitionCov
public import Quench.FK.ColourBlocks
public import Quench.FK.Spin

/-!
# Finite Potts mixing from two-point functions

For observables on any two lists of sites the covariance is controlled
by a sum of ordinary two-point connectivities. The estimate separates
the dependence in the random colouring from dependence between the
induced partitions. It has polynomial cost in the sizes of the lists
and no dependence on the number of intervening sites.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts

variable {V E I J C : Type*} [Fintype I] [Fintype J]

namespace Model

variable (P : Model V E) (r : Setoid V) (T : Finset E)
  (x : I → V) (y : J → V)

/-- A strict change of the induced partition changes the indicators
of both ordered pairs of two distinct marked vertices. -/
theorem reach_change {ω ξ : Finset E} (h : ω ⊆ ξ)
    (he : (r ⊔ links P.ends ω).comap x ≠ (r ⊔ links P.ends ξ).comap x) :
    2 ≤ P.reach r x x ξ - P.reach r x x ω := by
  let a := r ⊔ links P.ends ω
  let b := r ⊔ links P.ends ξ
  have hab : a ≤ b := sup_le_sup_left (links_mono P.ends h) _
  have hn : ∃ i j, b (x i) (x j) ∧ ¬a (x i) (x j) := by
    by_contra! hn
    exact he (Setoid.ext fun i j => ⟨fun hi => hab hi, hn i j⟩)
  obtain ⟨i,j,hb,ha⟩ := hn
  have hij : i ≠ j := fun h => ha (h ▸ a.refl' _)
  let R (u v : I) := P.connect r (x u,x v) ξ - P.connect r (x u,x v) ω
  have hr (u v) : 0 ≤ R u v := sub_nonneg.mpr (P.connect_mono r _ h)
  have h₁ (u v : I) (h₁ : b (x u) (x v)) (h₂ : ¬a (x u) (x v)) : 1 ≤ ∑ k, R u k := by
    have hu : R u v = 1 := by
      unfold R connect linked
      rw [ite_eq_left h₁, ite_eq_right h₂, sub_zero]
    exact hu.ge.trans (single_le_sum (s := univ) (fun k _ => hr u k) (mem_univ v))
  have hl := h₁ i j hb ha
  have hu := h₁ j i (b.symm' hb) (mt a.symm' ha)
  simp only [reach, ← sum_sub_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show ({i,j} : Finset I) ⊆ univ from subset_univ _) (f := fun u => ∑ k, R u k)
    (fun u _ _ => sum_nonneg fun v _ => hr u v))
  rw [sum_pair hij]
  linarith

variable [Fintype V] [DecidableEq V] [Fintype C] [Nonempty C]
  {f : (I → C) → ℝ} {g : (J → C) → ℝ} {A B : ℝ}

/-- The conditional expectation given the open edges. -/
def onBlock (f : (I → C) → ℝ) (ω : Finset E) :=
  colourMean ((r ⊔ links P.ends ω).comap x) f

omit [Fintype V] [DecidableEq V] in
theorem block_change (ha : 0 ≤ A) (hf : ∀ c, |f c| ≤ A)
    (ω ξ : Finset E) (h : ω ⊆ ξ) :
    |P.onBlock r x f ξ - P.onBlock r x f ω| ≤
      A * P.reach r x x ξ - A * P.reach r x x ω := by
  rw [← mul_sub]
  by_cases he : (r ⊔ links P.ends ω).comap x = (r ⊔ links P.ends ξ).comap x
  · rw [onBlock, onBlock, he, sub_self, abs_zero]
    exact mul_nonneg ha (sub_nonneg.mpr (P.reach_mono r x x h))
  refine (abs_sub _ _).trans ?_
  have hu := mul_le_mul_of_nonneg_left (P.reach_change r x h he) ha
  exact (add_le_add (colour_abs _ f hf) (colour_abs _ f hf)).trans (by linarith)

omit [DecidableEq V] in
theorem block_cov [DecidableEq E] (hq : 2 ≤ P.q)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hf : ∀ c, |f c| ≤ A) (hg : ∀ c, |g c| ≤ B) :
    |P.cov r T (P.onBlock r x f) (P.onBlock r y g)| ≤
      A * B * (2 * Fintype.card I * Fintype.card J * P.mean r T (P.reach r x y)) := by
  refine (P.cov_comparison r T (P.block_change r x ha hf) (P.block_change r y hb hg)).trans ?_
  rw [P.cov_scaled]
  exact mul_le_mul_of_nonneg_left (P.cov_reach r T x y hq) (mul_nonneg ha hb)

theorem colour_cov (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : ∀ c, |f c| ≤ A) (hg : ∀ c, |g c| ≤ B) (ω : Finset E) :
    |colourMean (r ⊔ links P.ends ω) (fun c => f (c ∘ x) * g (c ∘ y)) -
      P.onBlock r x f ω * P.onBlock r y g ω| ≤ 2 * A * B * P.reach r x y ω := by
  by_cases h : ∀ i j, ¬(r ⊔ links P.ends ω) (x i) (y j)
  · rw [colour_independent _ x y f g h, onBlock, onBlock, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (P.reach_nonneg _ _ _ _)
  push Not at h
  obtain ⟨i,j,h⟩ := h
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have h₁ := colour_abs (r ⊔ links P.ends ω) (fun c => f (c ∘ x) * g (c ∘ y))
    (M := A * B) (fun c => by
      rw [abs_mul]
      exact mul_le_mul (hf _) (hg _) (abs_nonneg _) ha)
  have h₂ : |P.onBlock r x f ω| * |P.onBlock r y g ω| ≤ A * B :=
    mul_le_mul (colour_abs _ _ hf) (colour_abs _ _ hg) (abs_nonneg _) ha
  exact (add_le_add h₁ h₂).trans (by
    rw [← two_mul, ← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (P.reach_one r x y ω i j h))

omit [Fintype V] [DecidableEq V] in
theorem abs_mean {f g : Finset E → ℝ} (h : ∀ ω, |f ω| ≤ g ω) :
    |P.mean r T f| ≤ P.mean r T g := by
  refine abs_le.mpr ⟨?_, P.mean_mono r T fun ω _ => (abs_le.mp (h ω)).2⟩
  rw [← neg_one_mul, ← P.mean_mul]
  exact P.mean_mono r T fun ω _ => by rw [neg_one_mul]; exact (abs_le.mp (h ω)).1

variable [DecidableEq C] [DecidableEq E]

omit [DecidableEq E] in
theorem spin_block (hc : P.q = Potts.q C) (f : (I → C) → ℝ) :
    P.spinMean r T (fun c => f (c ∘ x)) = P.mean r T (P.onBlock r x f) := by
  rw [P.edwards_sokal r T hc]
  exact P.mean_congr r T fun ω _ => colour_restrict _ x f

/-- A colour observable of either block may be arbitrary. Repeated
sites, overlapping blocks and nontrivial boundary wirings are allowed. -/
theorem spin_mixing (hc : P.q = Potts.q C) (hq : 2 ≤ P.q)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hf : ∀ c, |f c| ≤ A) (hg : ∀ c, |g c| ≤ B) :
    |P.spinCov r T (fun c => f (c ∘ x)) (fun c => g (c ∘ y))| ≤
      (2 + 2 * (Fintype.card I : ℝ) * Fintype.card J) * A * B *
        ∑ i, ∑ j, P.prob r T (x i,y j) := by
  have h₁ := P.abs_mean r T (P.colour_cov r x y ha hb hf hg)
  have h₂ := P.block_cov r T x y hq ha hb hf hg
  rw [mean_sub, mean_mul] at h₁
  rw [spinCov, P.edwards_sokal r T hc, P.spin_block r T x hc, P.spin_block r T y hc,
    ← P.mean_reach r T x y]
  rw [cov] at h₂
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Model

end Quench.FK
