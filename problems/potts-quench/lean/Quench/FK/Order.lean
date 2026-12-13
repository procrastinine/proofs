module

public import Quench.FK.Reveal

/-!
# Stochastic order and association on an arbitrary finite graph

Conditioning an edge open adds a wire. Its probability can be compared
before the disclosure by comparing connectivity on the smaller graph.
This gives the induction for stochastic order, without assuming a
positive-association or monotone-coupling theorem.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

namespace Model

variable {V E : Type*} {P Q : Model V E} {r s : Setoid V}

/-- A simultaneous increase of the edge odds. -/
structure Increase (P Q : Model V E) : Prop where
  q : P.q = Q.q
  ends : P.ends = Q.ends
  odds : ∀ e, P.odds e ≤ Q.odds e

theorem same (P : Model V E) : Increase P P := ⟨rfl, rfl, fun _ => le_rfl⟩

theorem Increase.conn (h : Increase P Q) (hr : r ≤ s) (a : V × V) (ω : Finset E) :
    P.connect r a ω ≤ Q.connect s a ω := by
  unfold connect
  rw [h.ends]
  exact Q.connect_order hr a ω

theorem Increase.chance {T : Finset E} (h : Increase P Q) {e : E}
    (hc : P.prob r T (P.ends e) ≤ Q.prob s T (Q.ends e)) :
    P.chance r T e ≤ Q.chance s T e := by
  have hF : P.factor r T (P.ends e) ≤ Q.factor s T (Q.ends e) := by
    unfold factor
    rw [h.q]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hc Q.qm_nonneg) _
  have hl := mul_nonneg (P.nonneg e) (P.factor_pos r T (P.ends e)).le
  have hu := mul_nonneg (Q.nonneg e) (Q.factor_pos s T (Q.ends e)).le
  have hprod := mul_le_mul_of_nonneg_right
    (mul_le_mul (h.odds e) hF (P.factor_pos r T (P.ends e)).le (Q.nonneg e)) Q.q_pos.le
  unfold Model.chance
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg P.q_pos hl)
    (add_pos_of_pos_of_nonneg Q.q_pos hu), h.q]
  linarith

variable [Finite V] (T : Finset E)

theorem Increase.comparison (h : Increase P Q) (hr : r ≤ s)
    {f g : Finset E → ℝ} (hf : ∀ ω ξ, ω ⊆ ξ → f ω ≤ g ξ) :
    P.mean r T f ≤ Q.mean s T g := by
  induction T using Finset.induction_on generalizing r s f g with
  | empty => rw [mean_empty, mean_empty]; exact hf _ _ le_rfl
  | @insert e T he ih =>
    have hc : P.chance r T e ≤ Q.chance s T e := by
      apply h.chance
      rw [h.ends]
      exact ih hr (fun ω _ hω => (h.conn hr _ ω).trans (Q.connect_mono s _ hω))
    have hrr := hr.trans (show s ≤ s ⊔ wire (Q.ends e) from le_sup_left)
    have hss : r ⊔ wire (P.ends e) ≤ s ⊔ wire (Q.ends e) := by
      rw [h.ends]
      exact sup_le_sup_right hr _
    have h₀ := ih hr hf
    have h₁ := ih hss (f := fun ω => f (insert e ω)) (g := fun ξ => g (insert e ξ))
      (fun _ _ hω => hf _ _ (insert_subset_insert e hω))
    have h₂ := ih hrr (f := f) (g := fun ξ => g (insert e ξ))
      (fun _ ξ hω => hf _ _ (hω.trans (subset_insert e ξ)))
    have ha := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr (Q.chance_mem s T e).2.le)
    have hb := mul_le_mul_of_nonneg_left h₁ (P.chance_mem r T e).1
    have hd := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hc)
    rw [mean_insert _ _ _ _ he, mean_insert _ _ _ _ he]
    linarith

theorem Increase.probability (h : Increase P Q) (hr : r ≤ s) (a : V × V) :
    P.prob r T a ≤ Q.prob s T a :=
  h.comparison T hr (fun ω _ hω => (h.conn hr a ω).trans (Q.connect_mono s a hω))

theorem Increase.marginal (h : Increase P Q) (hr : r ≤ s) (e : E) :
    P.chance r T e ≤ Q.chance s T e := by
  apply h.chance
  rw [h.ends]
  exact h.probability T hr _

theorem boundary_mono (P : Model V E) (hr : r ≤ s) {f : Finset E → ℝ} (hf : Monotone f) :
    P.mean r T f ≤ P.mean s T f := (P.same).comparison T hr (fun _ _ h => hf h)

variable (P : Model V E) (r : Setoid V)

theorem association {f g : Finset E → ℝ} (hf : Monotone f) (hg : Monotone g) :
    P.mean r T f * P.mean r T g ≤ P.mean r T (fun ω => f ω * g ω) := by
  induction T using Finset.induction_on generalizing r f g with
  | empty => simp only [mean_empty, le_refl]
  | @insert e T he ih =>
    let s := r ⊔ wire (P.ends e)
    have hle : r ≤ s := le_sup_left
    have hu {x : Finset E → ℝ} (hm : Monotone x) : Monotone (fun ω => x (insert e ω)) :=
      fun _ _ h => hm (insert_subset_insert e h)
    have hl {x : Finset E → ℝ} (hm : Monotone x) :
        P.mean r T x ≤ P.mean s T (fun ω => x (insert e ω)) :=
      P.same.comparison T hle fun _ ξ h => hm (h.trans (subset_insert e ξ))
    have hd := mul_nonneg (sub_nonneg.mpr (hl hf)) (sub_nonneg.mpr (hl hg))
    have hn := (P.chance_mem r T e).1
    have hp := sub_nonneg.mpr (P.chance_mem r T e).2.le
    have ha := mul_le_mul_of_nonneg_left (ih r hf hg) hp
    have hb := mul_le_mul_of_nonneg_left (ih s (hu hf) (hu hg)) hn
    have hc := mul_nonneg (mul_nonneg hn hp) hd
    rw [mean_insert _ _ _ _ he, mean_insert _ _ _ _ he, mean_insert _ _ _ _ he]
    dsimp only [s] at ha hb hc
    linarith

theorem cov_nonneg {f g : Finset E → ℝ} (hf : Monotone f) (hg : Monotone g) :
    0 ≤ P.cov r T f g := sub_nonneg.mpr (P.association T r hf hg)

theorem cov_decreasing {f g : Finset E → ℝ} (hf : Antitone f) (hg : Antitone g) :
    0 ≤ P.cov r T f g := by
  have h := P.association T r (f := fun ω => (-1) * f ω) (g := fun ω => (-1) * g ω)
    (fun _ _ hk => by simp [hf hk]) (fun _ _ hk => by simp [hg hk])
  rw [mean_mul, mean_mul] at h
  simpa [cov, sub_nonneg] using h

end Model

end Quench.FK
