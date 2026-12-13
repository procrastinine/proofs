import Gacs.ActiveCost
import Gacs.Interpolate

/-!
# A Poisson approximation before complete recovery

Use a function that bounds the number of possible changes. The error
depends on the initial value and the increase per flip, so a second
flip can occur without waiting for the first domain to finish growing.
-/

open Finset

noncomputable section

namespace Gacs.Readout

namespace Model

variable {X I R : Type*} [Fintype X] [DecidableEq X] [Fintype I] [Fintype R]
  [DecidableEq I] [DecidableEq R]
  (m : Model X I R) {h l r B D : ℝ} {P : X → ℝ}

structure Activity (P : X → ℝ) (B D : ℝ) : Prop where
  scale : 0 ≤ D
  correction : ∀ j x, P (m.write j x) ≤ P x
  flip : ∀ i x, P (m.flip i x) - P x ≤ B
  visible : ∀ x, m.traffic x ≤ D * P x

variable {m}

omit [DecidableEq I] in
theorem Activity.pointwise (hp : m.Activity P B D) (h : ℝ) (hr : 0 < r) (x : X) :
    mean P (m.classical (2*h^2/r) (atom x)) ≤ B * rate (Fintype.card I) h r := by
  rw [drift_eq]
  have h₁ := sum_nonpos (s := univ) fun j _ => sub_nonpos.mpr (hp.correction j x)
  have h₂ := sum_le_sum (s := univ) fun i _ => hp.flip i x
  apply (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*h^2/r))).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul]
  unfold rate
  ring

omit [DecidableEq I] in
theorem Activity.growth (hp : m.Activity P B D) (h : ℝ) (hr : 0 < r) (x : X)
    {t : ℝ} (ht : 0 ≤ t) :
    mean P (evolution (m.classical (2*h^2/r)) (atom x) t) ≤
      P x + B * rate (Fintype.card I) h r * t := by
  let L := m.classical (2*h^2/r)
  let b := B * rate (Fintype.card I) h r
  have ha : 0 ≤ 2*h^2/r := by positivity
  have he (u : ℝ) (hu : 0 ≤ u) : mean P (L (evolution L (atom x) u)) ≤ b := by
    have hz := (m.classical_law ha hu x).average (f := P) (b := b) (c := 0)
      ((mean P).comp (L.restrictScalars ℝ)) (fun y => by
        rw [zero_mul,add_zero]
        exact hp.pointwise h hr y)
    rw [zero_mul,add_zero] at hz
    exact hz
  have hf := drift_bound L P x (a := b) (b := 0) ht (by
    intro u hu
    rw [zero_mul,add_zero]
    exact he u hu.1)
  rw [zero_mul,zero_div,add_zero] at hf
  exact hf

theorem Activity.error (hp : m.Activity P B D) (hc : m.compatible)
    (hh : 0 < h) (hl : 0 < l) (hr : m.Reads r) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    mass (price h l) (m.error h r (evolution (m.classical (2*h^2/r)) (atom x) t)) ≤
      (quietCost (Fintype.card I) h r l + 16*h^2/(l*r)*D * P x) +
      16*h^2/(l*r)*D*B*rate (Fintype.card I) h r*t := by
  have hd := hp.scale
  have hr₀ := hr.positive
  have hg := hp.growth h hr₀ x ht
  let b := quietCost (Fintype.card I) h r l
  let c := 16*h^2/(l*r)*D
  have ha : 0 ≤ 2*h^2/r := by positivity
  have he := (m.classical_law ha ht x).average_mass (f := P) (b := b) (c := c)
    (m.error h r) (price_nn hh hl) (fun y => by
      apply (m.price_error hh hl hr hc y).trans
      unfold c
      rw [mul_assoc (16*h^2/(l*r)) D]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hp.visible y) (by positivity)))
  apply he.trans
  apply (add_le_add (le_refl b) (mul_le_mul_of_nonneg_left hg
    (by unfold c; positivity : 0 ≤ c))).trans_eq
  unfold b c
  ring

end Model

namespace Spins

variable {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  (s : Spins S I) {h l r t B D : ℝ} {P : Config S → ℝ}

theorem poisson (hh : 0 < h) (hl : 0 < l) (hr : s.model.Reads r)
    (hs : 4*(Fintype.card I:ℝ)*h ≤ l) (hk : ∀ A, A ≠ ∅ → l ≤ s.model.loss A)
    (hp : s.model.Activity P B D) (x : Config S) (ht : 0 ≤ t) :
    let q := rate (Fintype.card I) h r
    size (diagonal (evolution (s.lindblad h) (atom (x,x)) t) -
      evolution (s.model.classical (2*h^2/r)) (atom x) t) ≤
      4*q/l + (Model.quietCost (Fintype.card I) h r l + 16*h^2/(l*r)*D * P x)*t +
      16*h^2/(l*r)*D*B*q*t^2/2 := by
  have he : diagonal (evolution (s.lindblad h) (atom (x,x)) t) =
      Model.read (evolution (s.model.generator h) (Model.plain x) t) :=
    funext fun a => s.diagonal_evolve h x a t
  dsimp only
  rw [he]
  exact Gacs.Readout.compare _ _ (s.model.dressed h r) _ _ _ ht
    (fun _ hu => s.future hh hl hs hk hu) (s.model.read_dressed h r)
    (s.model.price_start hh hl hr.positive x)
    (fun _ hu => hp.error s.compatible hh hl hr x hu.1)

end Spins
end Gacs.Readout
