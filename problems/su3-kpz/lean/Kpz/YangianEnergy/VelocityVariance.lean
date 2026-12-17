import Kpz.YangianEnergy.VelocityCut

/-!
# The static variance cost of the half-ring test

Remove a strip at both ends of each half. Three terms with at least
one interior factor are exponentially small in the strip width.
The remaining product costs at most the square of the strip width.
-/

noncomputable section
open Fin.NatCast
open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Yangian.Periodic

variable {d L : ℕ} [NeZero L] {H K A B D J Z : ChainOp d L}

lemma segment_interior [NeZero d] (q : One d) {a b k : ℕ} (hk : a+k ≤ b-k) (hb : b ≤ L) :
    ‖segmentSpin (L:=L) q a b - segmentSpin q (a+k) (b-k)‖ ≤ 2*k*‖q‖ := by
  have h₁ := segment_short q a (show a+k ≤ L by omega)
  have h₂ := segment_short q (b-k) hb
  rw [Nat.add_sub_cancel_left] at h₁
  rw [segmentSpin_split q (b:=a+k) (by omega) (by omega),
    segmentSpin_split q hk (by omega),← add_assoc,add_right_comm,add_sub_cancel_right]
  refine (norm_add_le ..).trans ?_
  rw [show 2*(k:ℝ)*‖q‖ = k*‖q‖ + k*‖q‖ by ring]
  exact add_le_add h₁ (h₂.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show b-(b-k) ≤ k by omega)) (norm_nonneg _)))

omit [NeZero L] in
lemma interior_product [NeZero d] {A B X Y H : ChainOp d L} {R F : ℝ}
    (hh : Hᴴ = H) (hx : ‖A-X‖ ≤ F) (hy : ‖B-Y‖ ≤ F)
    (h₁ : ‖gibbs H 1 (X*B)‖ ≤ R) (h₂ : ‖gibbs H 1 (A*Y)‖ ≤ R)
    (h₃ : ‖gibbs H 1 (X*Y)‖ ≤ R) :
    ‖gibbs H 1 (A*B)‖ ≤ 3*R + F^2 := by
  have h := (norm_gibbs_le H ((A-X)*(B-Y)) 1 hh).trans ((norm_mul_le ..).trans
    (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)))
  have he : gibbs H 1 (A*B) = gibbs H 1 (X*B) + gibbs H 1 (A*Y) -
      gibbs H 1 (X*Y) + gibbs H 1 ((A-X)*(B-Y)) := by
    rw [sub_mul,mul_sub,mul_sub,gibbs_sub,gibbs_sub,gibbs_sub]
    abel
  rw [he]
  refine (norm_add_le ..).trans ((add_le_add ((norm_sub_le ..).trans
    (add_le_add ((norm_add_le ..).trans (add_le_add h₁ h₂)) h₃)) h).trans_eq ?_)
  ring

end Kpz.Yangian.Periodic

namespace Kpz.Yangian.RationalSquare

open Cells Periodic

variable {N d m L n r : ℕ} [NeZero d] [NeZero m] [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) {x : Flows}
    (hx : width x ≤ m) (U : UniformRing (d^m) ‖(Q.localTerm hx).bond‖)

local notation "H" => Q.flow (m*L) x
local notation "S" => segmentSpin (L := m*L) (V.act v)
local notation "C" => (4*U.C * U.ρ^r)
local notation "P" => (‖V.act v‖ * ((m*L:ℕ):ℝ))

lemma distant_halves {a b u w : ℕ} (hL : 4 ≤ L)
    (hab : a ≤ b) (hb : b+2*r+1 ≤ u) (hu : u ≤ w) (he : w+2*r ≤ L+a) :
    ‖gibbs H 1 (S (m*a) (m*b) * S (m*u) (m*w))‖ ≤ C * P * P := by
  have hz := Q.segment_mean v (hx.trans (Nat.le_mul_of_pos_right m (NeZero.pos L)))
  have h := Q.arc_pair hx U hL (OnInterval.spin _ m a b) (OnInterval.spin (V.act v) m u w)
    (r:=r) hab hb hu he (Or.inl (hz _ _))
  have := U.pos
  have := U.rate
  exact h.1.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (segmentSpin_norm ..) (by positivity))
    (segmentSpin_norm ..) (norm_nonneg _) (by positivity))

theorem velocity_variance (hn : 4*n = L) (hr : 1 ≤ r) (hrn : 8*r ≤ n) :
    ‖gibbs H 1 (S 0 (2*(m*n)) * S (2*(m*n)) (m*L))‖ ≤
      3 * (C * P * P) + (2*((m*(4*r):ℕ):ℝ)*‖V.act v‖)^2 := by
  let k := 4*r
  have hL : 4 ≤ L := by omega
  have h₁ := Q.distant_halves v hx U (r:=r) (a:=k) (b:=2*n-k)
    (u:=2*n) (w:=L) hL (by omega) (by omega) (by omega) (by omega)
  have h₂ := Q.distant_halves v hx U (r:=r) (a:=0) (b:=2*n)
    (u:=2*n+k) (w:=L-k) hL (by omega) (by omega) (by omega) (by omega)
  have h₃ := Q.distant_halves v hx U (r:=r) (a:=k) (b:=2*n-k)
    (u:=2*n+k) (w:=L-k) hL (by omega) (by omega) (by omega) (by omega)
  have e : 2*(m*n) = m*(2*n) := by ring
  rw [e]
  rw [Nat.mul_zero] at h₂
  have hmk := Nat.mul_le_mul_left m (show k+k ≤ 2*n by omega)
  have hmn := Nat.mul_le_mul_left m (show 2*n+k+k ≤ L by omega)
  simp only [Nat.mul_add] at hmk hmn
  have h₄ := segment_interior (V.act v) (a:=0) (b:=m*(2*n)) (k:=m*k) (L:=m*L)
    (by omega) (by omega)
  have h₅ := segment_interior (V.act v) (a:=m*(2*n)) (b:=m*L) (k:=m*k) (L:=m*L)
    (by omega) le_rfl
  rw [Nat.zero_add] at h₄
  simp only [Nat.mul_sub,Nat.mul_add] at h₁ h₂ h₃
  exact interior_product (Q.flow_herm x) h₄ h₅ h₁ h₂ h₃

end Kpz.Yangian.RationalSquare
