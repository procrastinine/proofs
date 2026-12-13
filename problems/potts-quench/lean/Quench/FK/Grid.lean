module

public import Quench.FK.Magnetization

/-!
# Potts spins on a finite square grid with arbitrary steps

Index each bond by its starting vertex and one of the two directions.
Different bonds can have the same endpoints. A region with free sides
is obtained by keeping a subset of these indices. The colour-difference
formula applies to any finite additive group of colours.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts Real

variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Nonempty C]

theorem Model.spin_difference [AddCommGroup C] (P : Model V E) (s : Setoid V) (T : Finset E)
    (hq : P.q = Potts.q C) (x y : V) (f : C → ℝ) (hf : ∑ a, f a = 0) (k : C) :
    P.spinMean s T (fun c => f (c x - c y - k)) = f (-k) * P.prob s T (x,y) := by
  let F (d u : C) := f (u-d-k)
  have hF (d : C) : ∑ u, F d u = 0 := by
    rw [← hf, ← Equiv.sum_comp (Equiv.subRight d |>.trans (Equiv.subRight k)) f]
    rfl
  have he (c : V → C) : f (c x - c y - k) = ∑ d, F d (c x) * δ (c y) d := by
    simp [δ,F]
  simp only [he, P.spin_mean_sum s T]
  have h (d : C) : P.spinMean s T (fun c => F d (c x) * δ (c y) d) =
      f (-k) / Potts.q C * P.prob s T (x,y) := by
    rw [P.spin_pair s T hq x y (F d) (fun a => δ a d) (hF d)]
    simp [F,δ]
  simp only [h,sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
  rw [show (Fintype.card C : ℝ) = Potts.q C from rfl,
    mul_div_cancel₀ _ (show Potts.q C ≠ 0 from (Nat.cast_pos.mpr Fintype.card_pos).ne')]

omit [Nonempty C] in
theorem Model.spin_total_free (P : Model V E) (T : Finset E)
    (hq : P.q = Potts.q C) (f : (V → C) → ℝ) :
    (∑ c, P.spinWeight T c * f c) = P.Z ⊥ T * P.spinMean ⊥ T f := by
  rw [Model.spinMean, P.spin_partition ⊥ T hq, mul_div_cancel₀ _ (P.Z_pos _ _).ne',
    Model.spinTotal, colour_eq_bot]

structure Grid (V : Type*) where
  right : V → V
  up : V → V

namespace Grid

variable (G : Grid V)

def step (b : Bool) := if b then G.up else G.right

def model (C : Type*) [Fintype C] [Nonempty C] : Model V (V × Bool) where
  q := q C
  one_le := by rw [q]; exact_mod_cast Fintype.card_pos (α := C)
  ends e := (e.1,G.step e.2 e.1)
  odds _ := √(q C)
  nonneg _ := sqrt_nonneg _

def W (c d : C) := 1 + √(q C) * δ c d

omit [Nonempty C] in
theorem W_swap (c d : C) : W c d = W d c := by rw [W, W, δ_symm]

omit [Fintype V] [DecidableEq V] in
theorem weight (T : Finset (V × Bool)) (x : V → C) :
    (G.model C).spinWeight T x = ∏ e ∈ T, W (x e.1) (x (G.step e.2 e.1)) := rfl

omit [DecidableEq V] in
theorem full (x : V → C) :
    (G.model C).spinWeight univ x =
      ∏ v, W (x v) (x (G.right v)) * W (x v) (x (G.up v)) := by
  rw [G.weight, Fintype.prod_prod_type]
  refine prod_congr rfl fun v _ => ?_
  rw [Fintype.prod_bool, mul_comm]
  rfl

end Grid

end Quench.FK
