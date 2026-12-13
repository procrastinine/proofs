import Gacs.CA

/-!
# Coupling two amplitude vectors after a partial read

The columns are real. For each read sector, a rank-one map takes the old
conditional vector to the new one. If sector probabilities match, its
transpose is the inverse on those vectors, and both maps are contractions.
There is no positivity or full support assumption on the amplitudes.
-/

noncomputable section

open Finset

namespace Gacs.Feedback

variable {X Y : Type*} [Fintype X]

def mass (a : X → ℝ) := ∑ x, a x ^ 2

def pair (a b : X → ℝ) := ∑ x, a x * b x

/-- Mutually transposed contractions, used as blocks of a skew generator. -/
structure Coupling (X : Type*) [Fintype X] where
  fwd : (X → ℝ) →ₗ[ℝ] (X → ℝ)
  rev : (X → ℝ) →ₗ[ℝ] (X → ℝ)
  dual : ∀ u v, pair u (fwd v) = pair (rev u) v
  left : ∀ v, mass (fwd v) ≤ mass v
  right : ∀ v, mass (rev v) ≤ mass v

namespace Coupling

variable [DecidableEq Y] (r : X → Y)

def block (y : Y) : Finset X := univ.filter (fun x => r x = y)

def prob (a : X → ℝ) (y : Y) := ∑ x ∈ block r y, a x ^ 2

def link (a b : X → ℝ) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun v x := b x * ((∑ z ∈ block r (r x), a z * v z) / prob r a (r x))
  map_add' u v := by
    ext x
    simp only [Pi.add_apply, mul_add, sum_add_distrib, add_div]
  map_smul' c v := by
    ext x
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (∑ z ∈ block r (r x), a z * (c * v z)) =
          c * ∑ z ∈ block r (r x), a z * v z from by
            rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
    ring

theorem apply_link (a b v : X → ℝ) (x : X) :
    link r a b v x = b x * ((∑ z ∈ block r (r x), a z * v z) / prob r a (r x)) := rfl

theorem follows {a b : X → ℝ} (h : prob r a = prob r b) (w : Y → ℝ) :
    link r a b (fun x => w (r x) * a x) = (fun x => w (r x) * b x) := by
  funext x
  have hs : (∑ z ∈ block r (r x), a z * (w (r z) * a z)) =
      w (r x) * prob r a (r x) := by
    unfold prob
    rw [mul_sum]
    apply sum_congr rfl
    intro z hz
    rw [(mem_filter.mp hz).2]
    ring
  rw [apply_link, hs, h]
  by_cases hp : prob r b (r x) = 0
  · have hb : b x ^ 2 ≤ prob r b (r x) :=
      single_le_sum (f := fun z => b z ^ 2) (fun z _ => sq_nonneg _)
        (mem_filter.mpr ⟨mem_univ _, rfl⟩)
    have hb' : b x = 0 := by nlinarith
    simp [hb']
  · rw [mul_div_cancel_right₀ _ hp, mul_comm]

variable [Fintype Y]

theorem norm_le {a b : X → ℝ} (h : prob r a = prob r b) (v : X → ℝ) :
    mass (link r a b v) ≤ mass v := by
  unfold mass
  rw [← sum_fiberwise univ r fun x => (link r a b v x) ^ 2,
    ← sum_fiberwise univ r fun x => (v x) ^ 2]
  refine sum_le_sum fun y _ => ?_
  let s := ∑ z ∈ block r y, a z * v z
  change (∑ z ∈ block r y, (link r a b v z) ^ 2) ≤ prob r v y
  have he : (∑ z ∈ block r y, (link r a b v z) ^ 2) =
      prob r b y * (s / prob r a y) ^ 2 := by
    unfold prob
    rw [sum_mul]
    apply sum_congr rfl
    intro z hz
    rw [apply_link, (mem_filter.mp hz).2, mul_pow]
    rfl
  rw [he, ← h]
  have ha : 0 ≤ prob r a y := sum_nonneg fun z _ => sq_nonneg _
  rcases ha.eq_or_lt with h₀ | hp
  · rw [← h₀, zero_mul]
    exact sum_nonneg fun z _ => sq_nonneg _
  have hs : s ^ 2 ≤ prob r a y * prob r v y :=
    sum_mul_sq_le_sq_mul_sq _ _ _
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hs ha]

theorem transpose {a b : X → ℝ} (h : prob r a = prob r b) (u v : X → ℝ) :
    pair u (link r a b v) = pair (link r b a u) v := by
  unfold pair
  rw [← sum_fiberwise univ r fun z => u z * link r a b v z,
    ← sum_fiberwise univ r fun z => link r b a u z * v z]
  apply sum_congr rfl
  intro y _
  change (∑ z ∈ block r y, u z * link r a b v z) =
      ∑ z ∈ block r y, link r b a u z * v z
  trans ((∑ z ∈ block r y, b z * u z) * (∑ z ∈ block r y, a z * v z)) / prob r b y
  · rw [sum_mul, sum_div]
    apply sum_congr rfl
    intro z hz
    rw [apply_link, (mem_filter.mp hz).2, h]
    ring
  · rw [mul_sum, sum_div]
    apply sum_congr rfl
    intro z hz
    rw [apply_link, (mem_filter.mp hz).2]
    ring

def matchRead (a b : X → ℝ) (h : prob r a = prob r b) : Coupling X where
  fwd := link r a b
  rev := link r b a
  dual := transpose r h
  left := norm_le r h
  right := norm_le r h.symm

end Coupling
end Gacs.Feedback
