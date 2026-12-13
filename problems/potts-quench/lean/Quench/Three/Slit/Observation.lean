module

public import Quench.Three.Slit.Cancellation

/-!
# Values of the spin observations away from the cut

On an ordinary edge set a centred difference observable is its value
at coincident colours times a connection probability. The exterior
left seam can also be evaluated after a shift of every row above it.
On the slit the surviving terms are ordinary connection probabilities.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Slit.Chart

open FK

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Grid V} {n i j : ℤ} (S : Chart G n)

def prob (i j : ℤ) := (G.model Colour).prob ⊥ S.edges (S.site 0 0,S.site i j)

omit [Fintype V] in
theorem prob_mem (i j : ℤ) : S.prob i j ∈ Set.Icc (0:ℝ) 1 :=
  (G.model Colour).prob_mem _ _ _

omit [Fintype V] in
theorem prob_origin : S.prob 0 0 = 1 := by
  rw [prob, Model.prob, ← (G.model Colour).mean_const ⊥ S.edges 1]
  refine Model.mean_congr _ _ _ fun ω _ => ?_
  exact ite_eq_left ((⊥ ⊔ links (G.model Colour).ends ω : Setoid V).refl' _)

theorem ordinary_sum (k : Colour) {f : Colour → ℝ} (hf : ∑ c, f c = 0) (i j : ℤ) :
    (∑ s, (G.model Colour).spinWeight S.edges s * f (S.read s k i j)) /
      (G.model Colour).Z ⊥ S.edges = f (-k) * S.prob i j := by
  rw [Model.spin_total_free _ _ rfl (fun s => f (S.read s k i j)),
    mul_div_cancel_left₀ _ ((G.model Colour).Z_pos _ _).ne',
    prob,Model.prob_symm]
  exact Model.spin_difference _ _ _ rfl _ _ _ hf k

theorem ordinary_observation
    (h : i = n ∨ j = n ∨ j = -n-1 ∨ (0 ≤ i ∧ j = 0)) (k : Colour)
    {f : Colour → ℝ} (hf : ∑ c, f c = 0) (v w : ℤ) :
    S.observation i j k f v w = f (-k) * S.prob v w := by
  simp only [observation, S.ordinary h]
  exact S.ordinary_sum k hf _ _

theorem left_observation (j : ℤ) {f : Colour → ℝ} (hf : ∑ c, f c = 0)
    {l : ℤ} (hl : l ∈ I n) :
    S.observation (-n-1) j (offset j) f (-n) l =
      f (upperMask j l - 1) * S.prob (-n) l := by
  have he (s : V → Colour) :
      S.read (S.upperShift j s) (offset j) (-n) l =
      S.read s (1-upperMask j l) (-n) l := by
    rw [read, read, upperShift, S.shift_colour _ _ S.lower hl,
      S.shift_colour _ _ S.origin S.origin, ← offset_left j]
    abel
  rw [observation,← Equiv.sum_comp (S.upperShift j)]
  simp only [S.upper_seam,he]
  rw [S.ordinary_sum _ hf,neg_sub]

def horizontalSum (i j : ℤ) :=
  S.observation i j (offset j) A i j + S.observation i j (offset j) B (i+1) j +
  (S.observation i (j-1) (offset (j-1)) C i j + S.observation i (j-1) (offset (j-1)) D (i+1) j)

def verticalSum (i j : ℤ) :=
  -(S.observation (i-1) j (offset j) B i j + S.observation (i-1) j (offset j) D i (j+1)) -
  (S.observation i j (offset j) A i j + S.observation i j (offset j) C i (j+1))

theorem vertical_sum (hi : i ∈ I n) (hj : j ∈ J n) :
    S.verticalSum i j = if deleted i j then (b-a)*S.prob i 0 else 0 := by
  unfold verticalSum
  split
  · rename_i hh
    obtain ⟨h,rfl⟩ := hh
    have h₁ : i-1 = n ∨ (0:ℤ) = n ∨ 0 = -n-1 ∨ (0 ≤ i-1 ∧ (0:ℤ) = 0) := by omega
    have h₂ : i = n ∨ (0:ℤ) = n ∨ 0 = -n-1 ∨ (0 ≤ i ∧ (0:ℤ) = 0) := by omega
    rw [S.ordinary_observation h₁ _ B_zero, S.ordinary_observation h₁ _ D_zero,
      S.ordinary_observation h₂ _ A_zero, S.ordinary_observation h₂ _ C_zero]
    simp [offset]
    ring
  rename_i h
  linarith [S.vertical_cancel (vertical_mem.mpr ⟨hi,hj,h⟩) (offset j)]

theorem horizontal_sum (hi : i ∈ J n) (hj : j ∈ I n) :
    S.horizontalSum i j =
      if 0 ≤ i ∧ j = 0 then -R * S.prob i 0 + (1+a)*S.prob (i+1) 0 else 0 := by
  have he := S.horizontal_cancel (horizontal_mem.mpr ⟨hi,hj⟩)
  unfold horizontalSum
  split
  · rename_i hh
    obtain ⟨h,rfl⟩ := hh
    have h₂ : i = n ∨ (0:ℤ) = n ∨ 0 = -n-1 ∨ (0 ≤ i ∧ (0:ℤ) = 0) := by omega
    rw [S.ordinary_observation h₂ _ A_zero, S.ordinary_observation h₂ _ B_zero] at he ⊢
    have hs : shifted i 0 = 0 := by simp [shifted,offset,ray,not_lt.mpr h]
    rw [hs] at he
    have ho : offset 0 = 1 := rfl
    rw [ho]
    simp only [neg_zero,A_at,B_at,A_minus,B_minus,b] at he ⊢
    linarith
  rename_i h
  have ho : offset j = shifted i j := by
    rw [shifted, ← offset_step i j (by omega), sub_add_cancel]
  rw [ho]
  exact he

end Quench.Potts.Three.Slit.Chart
