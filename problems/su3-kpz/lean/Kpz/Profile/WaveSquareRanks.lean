module

public import Kpz.Profile.WaveSquareProbe

/-!
# The rank scale and the cost of taking maxima

A block has nominal width w. With m blocks in dimension d this means
w = d / m, and the working moment order k is the integer part of √w.
The size condition makes the cost of a maximum over the blocks small
even after using Hölder's inequality.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Square

structure RankScale (m k : ℕ) (w : ℝ) : Prop where
  blocks : 0 < m
  space : 10^18*m ≤ w
  exponent : k = ⌊√w⌋₊

namespace RankScale

variable {m k p : ℕ} {w : ℝ}

lemma width (s : RankScale m k w) : 10^18 ≤ w := by
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from s.blocks)
  linarith only [s.space,h]

lemma width_pos (s : RankScale m k w) : 0 < w := by linarith only [s.width]

lemma order (s : RankScale m k w) : 10^9 ≤ k := by
  rw [s.exponent]
  apply Nat.le_floor
  apply (Real.le_sqrt (by positivity) s.width_pos.le).mpr
  norm_num
  linarith only [s.width]

lemma pos (s : RankScale m k w) : 0 < k := by have := s.order; omega

lemma plenty (s : RankScale m k w) : 10^9 * k ≤ w := by
  have hl : (10:ℝ)^9 ≤ k := by exact_mod_cast s.order
  have hk : (k:ℝ) ≤ √w := by rw [s.exponent]; exact Nat.floor_le (Real.sqrt_nonneg _)
  apply le_trans (mul_le_mul (hl.trans hk) hk (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  exact (Real.mul_self_sqrt s.width_pos.le).le

lemma test_length (s : RankScale m k w) : 16*k ≤ ⌊2*w⌋₊ := by
  apply Nat.le_floor
  push_cast
  linarith only [s.plenty,Nat.cast_nonneg (α:=ℝ) k]

lemma test_floor (s : RankScale m k w) :
    1.99*w ≤ (⌊2*w⌋₊:ℝ) ∧ (⌊2*w⌋₊:ℝ) ≤ 2*w := by
  exact ⟨by linarith only [s.width,Nat.lt_floor_add_one (2*w)],
    Nat.floor_le (by linarith only [s.width])⟩

lemma half_gap (s : RankScale m k w) {p q : ℕ} (hg : 0.99*w ≤ (q:ℝ)-p) :
    2 ≤ q-p ∧ 16*k ≤ 2*((q-p)/2) := by
  have he : (16:ℝ)*k + 2 + p ≤ q := by
    linarith only [s.width,s.plenty,hg]
  have h : 16*k + 2 + p ≤ q := by exact_mod_cast he
  omega

lemma cost (s : RankScale m k w) (hp : k ≤ p) :
    max (m:ℝ) 2 ≤ 1.001^p := by
  have hk : (10:ℝ)^9 ≤ k := by exact_mod_cast s.order
  have hm : max (m:ℝ) 2 ≤ (k:ℝ)^2 := by
    have ht : √w < k+1 := by rw [s.exponent]; exact Nat.lt_floor_add_one _
    have hw := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht.le 2
    rw [Real.sq_sqrt s.width_pos.le] at hw
    apply max_le <;> nlinarith only [s.space,hw,hk]
  have ht : k ≤ 5*(k/4) := by have := s.order; omega
  have hu : (k:ℝ)/5000 ≤ 1.001^(k/4) := by
    have h : (k:ℝ) ≤ 5*((k/4:ℕ):ℝ) := by exact_mod_cast ht
    rw [show (1.001:ℝ) = 1 + 0.001 by norm_num]
    exact le_trans (by linarith only [h]) (one_add_mul_le_pow (by norm_num) _)
  calc
    _ ≤ (k:ℝ)^2 := hm
    _ ≤ ((k:ℝ)/5000)^4 := by
      rw [show 4 = 2*2 by rfl,pow_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by nlinarith only [hk]) _
    _ ≤ (1.001^(k/4))^4 := pow_le_pow_left₀ (by positivity) hu _
    _ ≤ 1.001^p := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem maximum {ι : Type*} [Fintype ι] {g : Ω → ℝ} {f : ι → Ω → ℝ} {A : ℝ}
    (s : RankScale m k w) (hp : k ≤ p) (hi : Fintype.card ι ≤ max m 2)
    (ha : 0 ≤ A) (h : ∀ i, Control μ p (f i) A)
    (hg : AEStronglyMeasurable g μ) (hu : ∀ᵐ x ∂μ, ∃ i, ‖g x‖ ≤ ‖f i x‖) :
    Control μ p g (1.001*A) := by
  refine Control.of_choice (s.pos.trans_le hp) h hg hu (by positivity) ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right ((show (Fintype.card ι:ℝ) ≤ max (m:ℝ) 2 by
    exact_mod_cast hi).trans (s.cost hp)) (by positivity)

end RankScale

end Kpz.Profile.UniformColour.Certificate.Square
