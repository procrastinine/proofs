import Kpz.ModeExclusion.PulseAverage

/-!
# Pairing across an interval

Average a product of spins over both ends of a pulse. The two
collections of spin cuts lie a distance k apart. This places every
term of the first collection strictly to the left of the second after
both are averaged over k sites.
-/
noncomputable section

open Matrix Finset Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.LaxFamily
open scoped InnerProductSpace

namespace Kpz.ModeExclusion.Quantum

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  {T U : Hs d →L[ℂ] Hs d} {A B : Fin n → Hs d}

def dotAt (k : ℕ) (i : ℤ) :
    (Fin n → Hs d) →ₗ[ℂ] (Fin n → Hs d) →ₗ[ℂ] TraceSpace d :=
  LinearMap.mk₂ ℂ (fun x y => ∑ a, pair d (Sh i (y a)) (Sh (i-k) (x a)))
    (by intros; simp only [Pi.add_apply,map_add,sum_add_distrib])
    (by intros; simp only [Pi.smul_apply,map_smul,smul_sum])
    (by intros; simp only [Pi.add_apply,map_add,_root_.add_apply,sum_add_distrib])
    (by intros; simp only [Pi.smul_apply,map_smul,_root_.smul_apply,smul_sum])

lemma dotAt_eq (k : ℕ) (i : ℤ) (x y : Fin n → Hs d) :
    dotAt k i x y = ∑ a, pair d (Sh i (y a)) (Sh (i-k) (x a)) := rfl

lemma dotAt_norm (k : ℕ) (i : ℤ) (x y : Fin n → Hs d) :
    ‖dotAt k i x y‖ ≤ n * (‖x‖ * ‖y‖) := by
  rw [dotAt_eq]
  refine (norm_sum_le _ _).trans ?_
  have e (a : Fin n) :
      ‖pair d (Sh i (y a)) (Sh (i-k) (x a))‖ ≤ ‖x‖ * ‖y‖ := by
    refine (pair_norm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, mul_comm]
    exact mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun a _ => e a)

def edgePair (k m L : ℕ) :
    (Fin n → Hs d) →ₗ[ℂ] (Fin n → Hs d) →ₗ[ℂ] TraceSpace d :=
  (4 * (n:ℂ)^2)⁻¹ • ((m:ℂ)⁻¹ • ∑ i ∈ range m, (dotAt k i - dotAt k ((i:ℤ)+L)))

lemma edgePair_eq (k m L : ℕ) (x y : Fin n → Hs d) :
    edgePair k m L x y =
      (4 * (n:ℂ)^2)⁻¹ • cutMean m (fun i => dotAt k i x y - dotAt k ((i:ℤ)+L) x y) := by
  simp only [edgePair,cutMean,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.sub_apply]

theorem edgePair_norm (k m L : ℕ) (x y : Fin n → Hs d) :
    ‖edgePair k m L x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [edgePair_eq,norm_smul,norm_inv,norm_mul,norm_pow,Complex.norm_natCast,
    show ‖(4:ℂ)‖ = 4 by norm_num]
  have h (i : ℕ) (_ : i < m) :
      ‖dotAt k i x y - dotAt k ((i:ℤ)+L) x y‖ ≤ 2*n*(‖x‖ * ‖y‖) := by
    refine (norm_sub_le _ _).trans ((add_le_add (dotAt_norm k _ x y) (dotAt_norm k _ x y)).trans_eq ?_)
    ring
  refine (mul_le_mul_of_nonneg_left (cutMean_bound (by positivity) h) (by positivity)).trans ?_
  rcases Nat.eq_zero_or_pos n with hn|hn
  · simp [hn,mul_nonneg (norm_nonneg x) (norm_nonneg y)]
  · rw [inv_mul_le_iff₀ (by positivity)]
    have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

namespace SpinRow
variable (h : SpinRow S T A)
include h

theorem dot_equivariant (k : ℕ) (i : ℤ) (x y : Fin n → Hs d) :
    h.regular.act (dotAt k i x y) = dotAt k i (fun a => T (x a)) (fun a => T (y a)) := by
  rw [dotAt_eq,dotAt_eq,map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [h.multiplicative,h.shifts,h.shifts]

theorem edge_equivariant (k m L : ℕ) (x y : Fin n → Hs d) :
    h.regular.act (edgePair k m L x y) =
      edgePair k m L (fun a => T (x a)) (fun a => T (y a)) := by
  simp only [edgePair_eq,map_smul,map_cutMean,map_sub,h.dot_equivariant]

end SpinRow

end Kpz.ModeExclusion.Quantum
