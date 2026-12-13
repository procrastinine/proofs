import Kpz.Profile.WaveCompact

/-!
# From tracial tails to local approximations at every momentum

A row can have comparable tails on the two sides of a local interval.
Enlarging the interval alternately to the right and left allows us to use
the geometric fibre estimate. The length of the buffer includes a logarithm
to absorb the polynomial cost of this passage to the fibre.
-/
noncomputable section
open Real Matrix MeasureTheory Filter Set
open scoped Topology
namespace Kpz.Profile

open Kpz.Fibre Kpz.Setting Kpz.Rows Kpz.Transport
variable {d : ℕ} [NeZero d]
variable {B : Hs d →L[ℂ] Hs d} {C L : ℝ}

/-- A contraction on the tracial Hilbert space with exponential spatial
decay of the part outside the original interval plus a buffer of radius s. -/
structure TracialDecay (B : Hs d →L[ℂ] Hs d) (C L : ℝ) : Prop where
  translation : ShComm B
  contraction : ‖B‖ ≤ 1
  centered : ∀ X : Hs d, X ∈ H0 → B X ∈ H0
  decay : ∀ (r : ℕ) (X : Hs d), X ∈ HL (Iv (-(↑r:ℤ)) (2*r+1)) →
    X ∈ H0 → ‖X‖ ≤ 1 → ∀ s : ℕ,
    ‖B X - EL (Iv (-(↑(r+s):ℤ)) (2*(r+s)+1)) (B X)‖ ≤ C * exp (-(s:ℝ) / L)

theorem TracialDecay.fibre_error (h : TracialDecay B C L) (hC : 0 < C)
    (hL : 0 < L) {b : ℕ} (hb : 0 < b) (k : ℝ) {r : ℕ} {X : Hs d}
    (hX : X ∈ HL (Iv (-(↑r:ℤ)) (2*r+1))) (hX₀ : X ∈ H0) (hXn : ‖X‖ ≤ 1) :
    HasFib k (B X) (fibOp B k (fibK k X) : Kf d) ∧
    ‖fibOp B k (fibK k X) - fibK k (EL (Iv (-(↑(r+b):ℤ)) (2*(r+b)+1)) (B X))‖ ≤
      C * √(↑(2*(r+b)+1:ℕ) + 1) * (1 + 2*L)^2 * exp (-(b:ℝ)/(2*L)) := by
  let a := fun i : ℕ => -(↑(r+b+i/2):ℤ)
  let n := 2*(r+b)+1
  have hs : ∀ i, Iv (a i) (n+i) ⊆ Iv (a (i+1)) (n+(i+1)) := by
    intro i
    unfold a n
    apply Iv_subset <;> omega
  have hbd (i : ℕ) : ‖B X - EL (Iv (a i) (n+i)) (B X)‖ ≤
      C * exp (-(b:ℝ)/(2*L)) * exp (-(1/(2*L)))^i := by
    have hi : Iv (-(↑(r+(b+i/2)):ℤ)) (2*(r+(b+i/2))+1) ⊆ Iv (a i) (n+i) := by
      unfold a n
      apply Iv_subset <;> omega
    refine (norm_sub_EL_le (HL_mono hi (EL_mem _ _)) _).trans
      ((h.decay r X hX hX₀ hXn (b+i/2)).trans ?_)
    rw [mul_assoc, ← exp_nat_mul, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ hC.le
    rw [exp_le_exp]
    have hh : (b:ℝ)+i ≤ 2*↑(b+i/2:ℕ) := by exact_mod_cast (show b+i ≤ 2*(b+i/2) by omega)
    field_simp
    linarith
  have he : exp (-(1/(2*L))) < 1 := exp_lt_one_iff.mpr (by exact neg_neg_of_pos (by positivity))
  obtain ⟨e,he₁,he₂⟩ := hasFib_geom_tail k (h.centered X hX₀) hs (exp_pos _).le he hbd
  simp only [a, n, Nat.zero_div, add_zero] at he₁
  have hloc := hasFib_local k (EL_mem (Iv (-(↑(r+b):ℤ)) (2*(r+b)+1)) (B X))
    (EL_mem_H0 _ (h.centered X hX₀))
  have hv := he₁.add hloc
  rw [sub_add_cancel] at hv
  have hf := fibOp_eq_of_hasFib h.translation (b := fibK k X)
    (((hasFib_local k hX hX₀).apply_iff h.translation _).mp hv)
  refine ⟨by rw [hf]; exact hv,?_⟩
  rw [← Submodule.norm_coe, Submodule.coe_sub, hf, coe_fibK, add_sub_cancel_right]
  have hc := geom_const_le hC.le zero_lt_one (by positivity : 0 < 2*L) b n 1 zero_le_one
  simp only [one_mul, mul_one, div_one] at hc
  rw [neg_div] at he₂ ⊢
  exact he₂.trans hc

/-- Exponential tracial tails give a fibre operator at every momentum. -/
theorem TracialDecay.fibred (h : TracialDecay B C L) (hC : 0 < C) (hL : 0 < L)
    (k : ℝ) : Fibred k B := by
  refine Fibred.of_basis h.translation k fun w hw => ?_
  have he := h.fibre_error hC hL (b := 1) (by decide) k (ew_mem_HL_box w)
    (ew_mem_H0 hw.ne_zero) (norm_ew w).le
  exact ⟨_,he.1⟩

/-- The buffer need only be a fixed multiple of the decay length times
log(2N), even when the interval accumulated so far has length of order N³. -/
theorem TracialDecay.buffered (h : TracialDecay B C L) {N : ℝ} (hC : 0 < C)
    (hL : 0 < L) (hn : 1 ≤ N) (hl : 1 ≤ log (2*N)) (hc : 18*C ≤ N)
    {r b : ℕ} (hb : 300*L*log (2*N) ≤ b) (hr : ((r+b:ℕ):ℝ) ≤ N^3)
    (k : ℝ) {X : Hs d} (hX : X ∈ HL (Iv (-(↑r:ℤ)) (2*r+1)))
    (hX₀ : X ∈ H0) (hXn : ‖X‖ ≤ 1) :
    ‖fibOp B k (fibK k X) - fibK k (EL (Iv (-(↑(r+b):ℤ)) (2*(r+b)+1)) (B X))‖ ≤
      N^(-140:ℝ) := by
  have hN := zero_lt_one.trans_le hn
  have hl' := zero_lt_one.trans_le hl
  have hb' : 0 < (b:ℝ) := lt_of_lt_of_le (by positivity) hb
  have hbl : 300*L ≤ b := (le_mul_of_one_le_right (by positivity) hl).trans hb
  have hL' : L ≤ N^3 := by
    push_cast at hr
    linarith [show (0:ℝ) ≤ (r:ℝ) by positivity]
  have h₁ : √(↑(2*(r+b)+1:ℕ) + 1) ≤ 2*N^2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    have h₀ := hr.trans (pow_le_pow_right₀ hn (by decide : 3 ≤ 4))
    push_cast at h₀ ⊢
    linarith only [h₀,one_le_pow₀ hn (n := 4)]
  have h₂ : 1+2*L ≤ 3*N^3 := by linarith only [hL',one_le_pow₀ hn (n := 3)]
  have h₃ : exp (-(b:ℝ)/(2*L)) ≤ N^(-150:ℝ) := by
    rw [Real.rpow_def_of_pos hN (-150:ℝ),exp_le_exp,div_le_iff₀ (by positivity)]
    have he := Real.log_le_log hN (by linarith : N ≤ 2*N)
    linarith only [hb,mul_le_mul_of_nonneg_left he hL.le]
  apply (h.fibre_error hC hL (by exact_mod_cast hb') k hX hX₀ hXn).2.trans
  calc
    _ ≤ C*(2*N^2)*(3*N^3)^2*N^(-150:ℝ) := by gcongr
    _ = 18*C*N^8*N^(-150:ℝ) := by ring
    _ ≤ N*N^8*N^(-150:ℝ) := by gcongr
    _ = N^(-141:ℝ) := by
      rw [show N*N^8 = N^9 by ring,← Real.rpow_natCast,← Real.rpow_add hN]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)

end Kpz.Profile
