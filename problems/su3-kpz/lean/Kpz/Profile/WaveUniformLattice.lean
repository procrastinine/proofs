module

public import Kpz.Profile.WaveUniformAverage

/-!
# Averaging over a finite rectangle

Assign a vector to each vertex. If the squared distance between
comparable vertices is a difference of the same scalar potential,
then the short diagonals in successive squares are orthogonal.
This gives the observation-length estimate even when the rectangle
has no translation symmetry.
-/

@[expose] public section

noncomputable section

open Real Finset
open scoped RealInnerProductSpace

namespace Kpz.Profile.UniformColour.Certificate.Segment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A square of side `k` with variance at most `V` per edge and
at most `V*q²` across the short diagonals. Only the values inside
the square matter. -/
structure Lattice (X : ℕ → ℕ → E) (k : ℕ) (V q : ℝ) : Prop where
  potential : ∃ f : ℕ → ℕ → ℝ, ∀ a b i j, a ≤ i → b ≤ j → i ≤ k → j ≤ k →
    ‖X i j - X a b‖ ^ 2 = f i j - f a b
  forward : ∀ a b j, a+j ≤ k → b+j ≤ k →
    ‖X (a+j) (b+j) - X a b‖ ^ 2 ≤ 2*V*j
  across : ∀ a b, a < k → b < k → ‖X (a+1) b - X a (b+1)‖ ^ 2 ≤ V*q^2

namespace Lattice

variable {X : ℕ → ℕ → E} {a b i j n m k : ℕ} {V q : ℝ} (h : Lattice X k V q)

def gap (X : ℕ → ℕ → E) (a b n : ℕ) := X (a+n) b - X a (b+n)

def band (X : ℕ → ℕ → E) (a b n m : ℕ) := ∑ j ∈ range m, gap X (a+j) (b+j) n

include h

theorem orthogonal (hi : i < j) (ha : a+j < k) (hb : b+j < k) :
    ⟪gap X (a+i) (b+i) 1,gap X (a+j) (b+j) 1⟫ = 0 := by
  obtain ⟨f,hf⟩ := h.potential
  have u := hf (a+i+1) (b+i) (a+j+1) (b+j) (by omega) (by omega) (by omega) (by omega)
  have v := hf (a+i+1) (b+i) (a+j) (b+j+1) (by omega) (by omega) (by omega) (by omega)
  have w := hf (a+i) (b+i+1) (a+j+1) (b+j) (by omega) (by omega) (by omega) (by omega)
  have z := hf (a+i) (b+i+1) (a+j) (b+j+1) (by omega) (by omega) (by omega) (by omega)
  rw [real_inner_comm,gap,gap,inner_sub_left,inner_sub_right,inner_sub_right]
  rw [norm_sub_sq_real] at u v w z
  linarith only [u,v,w,z]

theorem square (ha : a+m ≤ k) (hb : b+m ≤ k) :
    ‖band X a b 1 m‖ ^ 2 ≤ (m:ℝ)*V*q^2 := by
  induction m with
  | zero => simp [band]
  | succ m ih =>
    have hx : ⟪band X a b 1 m,gap X (a+m) (b+m) 1⟫ = 0 :=
      by rw [band,sum_inner]; exact sum_eq_zero fun i hi =>
        h.orthogonal (mem_range.mp hi) (by omega) (by omega)
    rw [band,sum_range_succ,← band,norm_add_sq_real,hx,Nat.cast_succ]
    have he := h.across (a+m) (b+m) (by omega) (by omega)
    change ‖gap X (a+m) (b+m) 1‖ ^ 2 ≤ _ at he
    linarith only [he,ih (by omega) (by omega)]

omit h [InnerProductSpace ℝ E] in
lemma band_succ (a b n m : ℕ) :
    band X a b (n+1) m = band X (a+1) b n m + band X a (b+n) 1 m := by
  rw [band,band,band,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h₂ : a+1+j=a+j+1 := by omega
  have h₃ : b+n+j=b+j+n := by omega
  simp only [gap,h₂,h₃,← Nat.add_assoc]
  abel_nf

theorem bound (ha : a+n+m ≤ k) (hb : b+n+m ≤ k) :
    ‖band X a b n m‖ ≤ n * √((m:ℝ)*V*q^2) := by
  induction n generalizing a b with
  | zero => simp [band,gap]
  | succ n ih =>
    rw [band_succ,Nat.cast_succ,add_mul,one_mul]
    refine (norm_add_le _ _).trans (add_le_add (ih (by omega) (by omega)) ?_)
    exact Real.le_sqrt_of_sq_le (h.square (by omega) (by omega))

omit [InnerProductSpace ℝ E] in
theorem shift (hV : 0 ≤ V) (hk : n+j ≤ k) (hj : (j:ℝ) ≤ n*q) :
    ‖gap X 0 0 n - gap X j j n‖ ≤ 3*√(V*n*q) := by
  have h₁ := h.forward n 0 j hk (by omega)
  have h₂ := h.forward 0 n j (by omega) hk
  have hp : 0 ≤ V*n*q := by
    rw [mul_assoc]
    exact mul_nonneg hV ((by positivity : 0 ≤ (j:ℝ)).trans hj)
  rw [gap,gap,zero_add,add_comm j,sub_sub_sub_comm]
  simp only [zero_add] at h₁ h₂
  refine (norm_sub_le _ _).trans ?_
  rw [norm_sub_rev (X n 0),norm_sub_rev (X 0 n)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hp]
  linarith only [h₁,h₂,hp,mul_le_mul_of_nonneg_left hj hV,
    sq_nonneg (‖X (n+j) j - X n 0‖ - ‖X j (n+j) - X 0 n‖)]

/-- The padding grows with the square root of the one-step
variance divided by the edge budget. -/
theorem length (hV : 0 ≤ V) (hq : 0 ≤ q) (hk : n+⌊n*q⌋₊+1 ≤ k) :
    ‖X n 0 - X 0 n‖^2 ≤ V*n*(16*q) := by
  let m := ⌊n*q⌋₊+1
  have hm : 0 < (m:ℝ) := by unfold m; positivity
  have hm' : n*q ≤ (m:ℝ) := by
    unfold m
    rw [Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  have hh : ‖band X 0 0 n m‖ ≤ m * √(V*n*q) := by
    refine (h.bound (by omega) (by omega)).trans ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ V*n*m*q)]
  let Y := fun j => gap X 0 0 n - gap X j j n
  have hY : ‖∑ j ∈ range m, Y j‖ ≤ m * (3*√(V*n*q)) := by
    refine (norm_sum_le _ _).trans ?_
    have he (j : ℕ) (hj : j ∈ range m) : ‖Y j‖ ≤ 3*√(V*n*q) := by
      have hx : j ≤ ⌊n*q⌋₊ := Nat.le_of_lt_succ (mem_range.mp hj)
      exact h.shift hV (by omega) ((Nat.cast_le.mpr hx).trans (Nat.floor_le (by positivity)))
    simpa only [card_range,nsmul_eq_mul] using sum_le_card_nsmul (range m) (fun j => ‖Y j‖) _ he
  have he : (m:ℝ) • (X n 0 - X 0 n) = (∑ j ∈ range m, Y j) + band X 0 0 n m := by
    simp only [Y,sum_sub_distrib,sum_const,card_range,band,zero_add,sub_add_cancel,
      Nat.cast_smul_eq_nsmul,gap,smul_sub]
  have hg : ‖X n 0 - X 0 n‖ ≤ 4*√(V*n*q) := by
    apply le_of_mul_le_mul_left _ hm
    rw [← Real.norm_of_nonneg hm.le,← norm_smul,he,Real.norm_of_nonneg hm.le]
    exact (norm_add_le _ _).trans (by linarith only [hY,hh])
  refine (pow_le_pow_left₀ (norm_nonneg _) hg 2).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  ring

end Lattice

end Kpz.Profile.UniformColour.Certificate.Segment
