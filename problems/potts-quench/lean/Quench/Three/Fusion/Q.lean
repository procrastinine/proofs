module

public import Quench.Three.Fusion.Bulk

/-!
# Continuation of the second bulk factor

The ratio G(t)/(G(t−1/2)−1) reduces to d(t+3/2)/d(t+1/2).
This formula removes the common zero at 3/2 before performing
either of the two extensions of the central factor.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Inversion

variable (β : Bulk ell) {t : ℂ}

def ratio (t : ℂ) := d (t+3/2) / d (t+1/2)
def Q₀ (t : ℂ) := normW t ^ 2 / P β t
def Q₁ (t : ℂ) := P β (t-1) * ratio t ^ 2
def Q₂ (t : ℂ) := (normW (t-3/2)-1)^2 / P β (t-2) * ratio t ^ 2
def Qright := cut (1/2) (Q₀ β) (cut (3/2) (Q₁ β) (Q₂ β))
def Q (t : ℂ) := if 0 ≤ t.re then Qright β t else star (Qright β (-star t))

theorem normW_d (t : ℂ) : normW t = -(d (t-3/2) * d (t+3/2)) := by
  rw [d_pair, normW_mid, zero_sub, neg_neg]

theorem normW_d_one (t : ℂ) : normW t - 1 = -(d (t-1) * d (t+1)) := by
  rw [d_pair, normW_one, neg_sub]

theorem normW_ratio (h : 0 ≤ t.re) (h' : t.re ≤ 5/2) :
    (normW (t-1/2)-1) * ratio t = normW t := by
  have hd : d (t+1/2) ≠ 0 := d_nonzero (by simp; linarith) (by simp; linarith)
  rw [ratio, normW_d_one, normW_d t,
    show t-1/2-1 = t-3/2 by ring, show t-1/2+1 = t+1/2 by ring]
  rw [neg_mul, mul_assoc, mul_div_cancel₀ _ hd]

theorem Q_middle (h : t.re = 1/2) : Q₀ β t = Q₁ β t := by
  have hs := P_shift β (t := t-1/2) (by simp [h])
  rw [show t-1/2-1/2 = t-1 by ring, sub_add_cancel] at hs
  rw [Q₀, Q₁, div_eq_iff (P_ne β _), ← normW_ratio (by linarith : 0 ≤ t.re) (by linarith),
    mul_pow, ← hs]
  ring

theorem Q_outer (h : t.re = 3/2) : Q₁ β t = Q₂ β t := by
  have hs := P_shift β (t := t-3/2) (by simp [h])
  rw [show t-3/2-1/2 = t-2 by ring, show t-3/2+1/2 = t-1 by ring] at hs
  rw [Q₁, Q₂, ← hs, mul_div_cancel_left₀ _ (P_ne β _)]

theorem Q_join (h : t.re = 1/2) :
    Q₀ β t = cut (3/2) (Q₁ β) (Q₂ β) t := by
  rw [cut_left (by linarith : t.re ≤ 3/2), Q_middle β h]

theorem Q_mirror (t : ℂ) : Q β (-star t) = star (Q β t) := by
  have hr : (-star t).re = -t.re := by simp
  rcases lt_trichotomy t.re 0 with h | h | h
  · rw [Q, Q, ite_eq_left (by linarith : 0 ≤ (-star t).re), ite_eq_right h.not_ge, star_star]
  · rw [Q, Q, ite_eq_left (by linarith : 0 ≤ (-star t).re), ite_eq_left h.ge, Qright,
      cut_left (by linarith : (-star t).re ≤ 1/2), cut_left (by linarith : t.re ≤ 1/2),
      Q₀, Q₀, normW_star, P_mirror β (by simp [strip,h]), star_div₀, star_pow]
  rw [Q, Q, ite_eq_right (by linarith : ¬ 0 ≤ (-star t).re), ite_eq_left h.le,
    star_neg, star_star, neg_neg]

theorem Q_central (h : t ∈ strip) : Q β t = normW t ^ 2 / P β t := by
  have ht := abs_le.mp (show |t.re| ≤ 1/2 from h)
  rcases le_total 0 t.re with e | e
  · rw [Q, ite_eq_left e, Qright, cut_left ht.2, Q₀]
  have hr : (-star t).re = -t.re := by simp
  apply star_injective
  rw [← Q_mirror β, Q, ite_eq_left (by linarith : 0 ≤ (-star t).re), Qright,
    cut_left (by linarith : (-star t).re ≤ 1/2), Q₀, normW_star, P_mirror β h, star_div₀, star_pow]

theorem Q_middle_eq (h : 1/2 ≤ t.re) (h' : t.re ≤ 3/2) :
    Q β t = P β (t-1) * ratio t ^ 2 := by
  rw [Q, ite_eq_left (by linarith : 0 ≤ t.re), Qright, cut_right h (fun _ => Q_join β),
    cut_left h', Q₁]

theorem Q_outer_eq (h : 3/2 ≤ t.re) :
    Q β t = (normW (t-3/2)-1)^2 / P β (t-2) * ratio t ^ 2 := by
  rw [Q, ite_eq_left (by linarith : 0 ≤ t.re), Qright,
    cut_right (by linarith : 1/2 ≤ t.re) (fun _ => Q_join β),
    cut_right h (fun _ => Q_outer β), Q₂]

end Quench.Potts.Three.Spectral
end
