import Gacs.SpinBoundary

/-!
# Absorbing a Hamiltonian crossing by the local depolarization

We compare the squared norms of all partial traces after division
by `z^|S|`, where `z` decreases toward one. At any maximizing set
a crossing is controlled by the sum of losses at the sites where
the interaction meets that set. The constant stays bounded as
`z` decreases.
-/

open Finset Real

noncomputable section

namespace Gacs.Depolarization

theorem power_chord {z R : ℝ} (hz : 1 ≤ z) (hR : z ≤ R) (n : ℕ) :
    (z^n-1)*(R-1) ≤ (z-1)*(R^n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := mul_le_mul hR ih
      (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hz)) (by linarith))
      (by linarith)
    rw [pow_succ, pow_succ]
    linarith

def distortion (w : ℝ) := √(w^2/(w^2-1))

theorem dist_nonneg (w : ℝ) : 0 ≤ distortion w := sqrt_nonneg _

theorem increment {z w E D : ℝ} (hz : 1 ≤ z) (hw : 1 < w)
    (hzw : z ≤ w^2) (he : 0 ≤ E) (hd : 0 ≤ D)
    (hh : (z-1)*E ≤ z*D) (n : ℕ) :
    (z^n-1)*E ≤ (distortion w * w^n)^2 * D := by
  have h1 : 0 < w^2-1 := by nlinarith
  have h2 := (power_chord hz hzw n).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by linarith))
  have h3 := mul_le_mul_of_nonneg_right h2 he
  have h4 := mul_le_mul_of_nonneg_right
    (hh.trans (mul_le_mul_of_nonneg_right hzw hd)) (show 0 ≤ (w^2)^n by positivity)
  rw [mul_pow, distortion, sq_sqrt (div_nonneg (sq_nonneg w) h1.le),
    div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ h1, pow_right_comm w n 2]
  linarith

variable {X P : Type*} [DecidableEq X] [Fintype P]
  {s : P → Finset X} {S : Finset X} {v : P → ℝ} {z w : ℝ}

def Peak (s : P → Finset X) (v : P → ℝ) (S : Finset X) (z : ℝ) : Prop :=
  ∀ A, energy s A v * z^S.card ≤ energy s S v * z^A.card

namespace Peak

theorem add_sites (p : Peak s v S z) (hz : 1 ≤ z) (F : Finset X) :
    energy s (S ∪ F) v - energy s S v ≤ (z^F.card - 1)*energy s S v := by
  have h := (p (S ∪ F)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (card_union_le S F))
      (energy_nonneg s _ _))
  have hp : 0 < z^S.card := pow_pos (lt_of_lt_of_le zero_lt_one hz) _
  rw [pow_add] at h
  apply le_of_mul_le_mul_right _ hp
  linarith

theorem lose_site (p : Peak s v S z) (hz : 1 ≤ z) {i : X} (hi : i ∈ S) :
    (z-1)*energy s S v ≤ z * loss s S v i := by
  have h := p (S.erase i)
  conv at h => lhs; rw [← card_erase_add_one hi, pow_succ]
  rw [loss]
  apply le_of_mul_le_mul_right _ (pow_pos (lt_of_lt_of_le zero_lt_one hz) (S.erase i).card)
  linarith

theorem lose_sites (p : Peak s v S z) (hz : 1 ≤ z) :
    S.card * ((z-1) * energy s S v) ≤ z * ∑ i ∈ S, loss s S v i := by
  simpa [← mul_sum] using (sum_le_sum (s := S) fun _ hi => p.lose_site hz hi)

theorem crossing (p : Peak s v S z) (hz : 1 ≤ z) (hw : 1 < w)
    (hzw : z ≤ w^2) (d : Turn s) :
    d.change v S ≤ 2 * distortion w * (d.h * w^d.F.card) *
      ∑ i ∈ S ∩ d.F, loss s S v i := by
  let D := ∑ i ∈ S ∩ d.F, loss s S v i
  have hd : 0 ≤ D := sum_nonneg fun _ _ => loss_nonneg _ _ _ _
  have hx : 0 ≤ energy s (S ∪ d.F) v - energy s S v :=
    sub_nonneg.mpr (monotone s v subset_union_left)
  have he : 0 ≤ energy s S v - energy s (S \ d.F) v :=
    sub_nonneg.mpr (monotone s v sdiff_subset)
  have hc : energy s S v - energy s (S \ d.F) v ≤ D := remove_set _ _ _ _
  have hh := d.nonneg
  have hb := dist_nonneg w
  have hw' : 0 < w := by linarith
  apply le_of_sq_le_sq _ (by change 0 ≤ _ * D; positivity)
  apply (d.crossing v S).trans
  by_cases h : (S ∩ d.F).Nonempty
  · obtain ⟨i, hi⟩ := h
    have hhi : loss s S v i ≤ D := single_le_sum (fun j _ => loss_nonneg s S v j) hi
    have hl := (p.lose_site hz (mem_inter.mp hi).1).trans
      (mul_le_mul_of_nonneg_left hhi (by linarith))
    have hu := (p.add_sites hz d.F).trans
      (increment hz hw hzw (energy_nonneg _ _ _) hd hl d.F.card)
    refine le_trans (mul_le_mul hc (mul_le_mul_of_nonneg_left hu (sq_nonneg (2*d.h)))
      (mul_nonneg (sq_nonneg _) hx) hd) ?_
    dsimp [D]
    exact le_of_eq (by ring)
  · have heq : D = 0 := by simp [D,not_nonempty_iff_eq_empty.mp h]
    have hzero : energy s S v - energy s (S \ d.F) v = 0 := by linarith
    rw [hzero, zero_mul]
    exact sq_nonneg _

end Peak

variable {I : Type*} [Fintype I]

def Through (d : I → Turn s) (w ε : ℝ) : Prop :=
  ∀ x, ∑ i, (if x ∈ (d i).F then (d i).h * w^(d i).F.card else 0) ≤ ε

theorem incidence {d : I → Turn s} {ε : ℝ} (h : Through d w ε) (S : Finset X) (v : P → ℝ) :
    ∑ i, (d i).h * w^(d i).F.card * (∑ x ∈ S ∩ (d i).F, loss s S v x) ≤
      ε * ∑ x ∈ S, loss s S v x := by
  have he (i : I) : (d i).h * w^(d i).F.card * (∑ x ∈ S ∩ (d i).F, loss s S v x) =
      ∑ x ∈ S, (if x ∈ (d i).F then (d i).h * w^(d i).F.card else 0) * loss s S v x := by
    rw [← sum_ite_mem S (d i).F (loss s S v), mul_sum]
    exact sum_congr rfl fun x _ => by split <;> ring
  simp only [he]
  rw [sum_comm, mul_sum]
  refine sum_le_sum ?_
  intro x _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (h x) (loss_nonneg s S v x)

def decay (w ε : ℝ) := 2 - 4 * distortion w * ε

theorem Peak.rate_le (p : Peak s v S z) (hz : 1 ≤ z) (hw : 1 < w)
    (hzw : z ≤ w^2) {d : I → Turn s} {ε : ℝ} (h : Through d w ε) :
    rate d v S ≤ -decay w ε * (∑ i ∈ S, loss s S v i) := by
  have hu := sum_le_sum (s := univ) fun i _ => p.crossing hz hw hzw (d i)
  have hf := mul_le_mul_of_nonneg_left (incidence h S v)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (dist_nonneg w))
  have hs : ∑ i, (d i).change v S ≤
      2 * distortion w * (ε * ∑ i ∈ S, loss s S v i) := by
    apply hu.trans
    apply le_trans _ hf
    rw [mul_sum]
    exact sum_le_sum fun i _ => le_of_eq (mul_assoc _ _ _)
  unfold rate decay
  linarith

theorem Peak.rate_scaled (p : Peak s v S z) (hz : 1 ≤ z) (hw : 1 < w)
    (hzw : z ≤ w^2) {d : I → Turn s} {ε : ℝ} (h : Through d w ε)
    (hκ : 0 ≤ decay w ε) :
    rate d v S * z ≤ energy s S v * S.card * (-decay w ε * (z-1)) := by
  have h₁ := mul_le_mul_of_nonneg_right (p.rate_le hz hw hzw h) (show 0 ≤ z by linarith)
  have h₂ := mul_le_mul_of_nonneg_left (p.lose_sites hz) hκ
  linarith

end Gacs.Depolarization
