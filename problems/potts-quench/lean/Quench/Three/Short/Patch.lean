module

public import Quench.Three.Short.Rectangle
public import Quench.Potts.Torus.SpinAxisDifference
public import Quench.Potts.Torus.SpinShortSum

/-!
# An integrable modulus for a displacement on a square torus

Deleting half of the shorter time arc on both sides of a mark
leaves a rectangle of bounded aspect ratio. The point bound on
that rectangle pays for the displacement. Interpolating with the
original bound preserves summability along a row.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open SpinTorus FK Spectral Real
open scoped Classical

variable {f : Colour → ℝ} {N m n j : ℕ} {u a C : ℝ}


def Patch (f : Colour → ℝ) (u C : ℝ) : Prop :=
  ∀ (n m : ℕ) [NeZero n] [NeZero m], m ≤ n → n ≤ 2*m →
    ∀ i : Fin m, axis normalization f n i.val (m-i.val) ≤
      (C * meanSpin normalization f n) * ((n:ℝ)/(span i+1:ℕ))^u

theorem ShortSquare.patch (h : ShortSquare f) (hf : ∑ i, f i = 0)
    (hv : spinVariance f = 1) (hu : 59/60 < u) (hu' : u < 1) :
    ∃ C : ℝ, 0 < C ∧ Patch f u C := by
  obtain ⟨K,hK,hk⟩ := h.point hf hv hu hu' (show 1 ≤ (2:ℝ) by norm_num)
  refine ⟨K,hK,fun n m _ _ hm hn i => ?_⟩
  have hh := hk n m n (NeZero.pos n) (by rw [min_eq_left hm]; exact_mod_cast hn)
    (by rw [max_eq_right hm]; linarith [Nat.cast_nonneg (α := ℝ) n]) i 0
  rw [show span (0 : Fin n) = 0 by simp [span],max_eq_left (Nat.zero_le _),
    SpinTorus.correlation,axis_point] at hh
  exact ((le_abs_self _).trans hh).trans_eq (by ring)

def moveCost := 4 + 8 * moveConstant

theorem moveCost_pos : 0 < moveCost := by
  have := moveConstant_pos
  unfold moveCost
  positivity

variable [NeZero n]

theorem Patch.bound (h : Patch f u C) (i p : Fin n) :
    |SpinTorus.correlation normalization f i p| ≤
      (C * meanSpin normalization f n) * ((n:ℝ)/(span i+1:ℕ))^u :=
  (point_axis calibrated f i p).trans (h n n le_rfl (by omega) i)

theorem Patch.remove (h : Patch f u C) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hC : 0 < C) (i : Fin n) {k : ℕ} (hk : 2*k ≤ span i) :
    axis normalization f n (i.val-k) (n-i.val-k) ≤
      2 * ((C * meanSpin normalization f n) * ((n:ℝ)/(span i+1:ℕ))^u) := by
  have hi := span_le i
  have hi' : span i ≤ i.val ∧ span i ≤ n-i.val := ⟨min_le_left _ _,min_le_right _ _⟩
  have hn := NeZero.pos n
  let : NeZero (n-2*k) := ⟨by omega⟩
  let p : Fin (n-2*k) := ⟨i.val-k,by omega⟩
  have hh := h n (n-2*k) (by omega) (by omega) p
  rw [show p.val=i.val-k from rfl,show n-2*k-(i.val-k) = n-i.val-k by omega] at hh
  have h₀ := meanSpin_nonneg calibrated f n
  refine hh.trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h₁ : (n:ℝ)/(span p+1:ℕ) ≤ 2 * ((n:ℝ)/(span i+1:ℕ)) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),mul_comm (2:ℝ),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact_mod_cast (show span i+1 ≤ 2*(span p+1) by unfold span; dsimp [p];omega)
  refine (rpow_le_rpow (by positivity) h₁ hu).trans ?_
  rw [mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num) hu') (by positivity)

theorem Patch.difference (h : Patch f u C) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hC : 0 < C) (i p : Fin n) :
    |SpinTorus.correlation normalization f i (0:Fin n) - SpinTorus.correlation normalization f i p| ≤
      p.val/(span i+1:ℕ) * (moveCost * (C * meanSpin normalization f n) *
        ((n:ℝ)/(span i+1:ℕ))^u) := by
  have h₀ := meanSpin_nonneg calibrated f n
  have hv := moveConstant_pos
  by_cases hi : 2 ≤ span i
  · let k := span i / 2
    have hki : 2*k ≤ span i := by unfold k;omega
    have hk : 0 < k := by unfold k;omega
    have he : (↑(span i+1:ℕ):ℝ) ≤ 4 * k := by
      exact_mod_cast (show span i+1 ≤ 4*k by unfold k;omega)
    have h₁ : span i ≤ i.val ∧ span i ≤ n-i.val := ⟨min_le_left _ _,min_le_right _ _⟩
    refine (point_difference calibrated f i p hk (by omega) (by omega) (by omega)).trans
      ((mul_le_mul_of_nonneg_left (h.remove hu hu' hC i hki) (by positivity)).trans ?_)
    have hc : moveConstant * p.val/k * 2 ≤ (p.val:ℝ)/(span i+1:ℕ) * moveCost := by
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
      rw [moveCost]
      linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ moveConstant * p.val by positivity),
        show (0:ℝ) ≤ p.val * k by positivity]
    have hp := mul_le_mul_of_nonneg_right hc
      (show 0 ≤ (C * meanSpin normalization f n) * ((n:ℝ)/(span i+1:ℕ))^u by positivity)
    convert hp using 1 <;> ring
  by_cases hp : p = 0
  · subst p; simp
  have h₁ := abs_sub _ _ |>.trans (add_le_add (h.bound i 0) (h.bound i p))
  rw [← two_mul] at h₁
  refine h₁.trans ?_
  have hh : 2 ≤ (p.val:ℝ)/(span i+1:ℕ) * moveCost := by
    have hp' : 0 < p.val := Nat.pos_of_ne_zero fun e => hp (Fin.ext e)
    have h₂ : 2*(↑(span i+1:ℕ):ℝ) ≤ 4*p.val := by exact_mod_cast
      (show 2*(span i+1) ≤ 4*p.val by omega)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),moveCost]
    linarith [mul_pos (show 0 < (p.val:ℝ) by positivity) hv]
  exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by ring)

theorem Patch.modulus (h : Patch f u C) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hC : 0 < C) (ha : 0 ≤ a) (ha' : a ≤ 1) (i p : Fin n) :
    |SpinTorus.correlation normalization f i (0:Fin n) - SpinTorus.correlation normalization f i p| ≤
      ((moveCost * (C * meanSpin normalization f n)) * ((p.val:ℝ)/n)^a) *
        ((n:ℝ)/(span i+1:ℕ))^(u+a) := by
  have h₀ := meanSpin_nonneg calibrated f n
  have hv := moveConstant_pos
  have hm : 2 ≤ moveCost := by rw [moveCost]; linarith
  refine contact_interpolate (NeZero.pos _) (by omega) u ha ha'
    (by have := moveCost_pos; positivity) ?_ (h.difference hu hu' hC i p)
  refine (abs_sub _ _).trans ((add_le_add (h.bound i 0) (h.bound i p)).trans ?_)
  rw [← two_mul,mul_assoc moveCost]
  exact mul_le_mul_of_nonneg_right hm (by positivity)

end Quench.Potts.Three.Magnetic
end
