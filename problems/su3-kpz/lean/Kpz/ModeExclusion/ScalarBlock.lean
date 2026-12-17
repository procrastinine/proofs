import Kpz.ModeExclusion.SpinSquare

/-!
# The scalar pulse on a finite observation interval

All formulas are exact at fixed physical width and auxiliary spin.
A spin window inside the observation interval has the same pairing
with the pulse regardless of its position or the overall length.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}
open Kpz.LaxFamily Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Optical
open Kpz.Profile.Cut.Innovation

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n a s : ℕ}
  {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  (R : RectangleModule ι d a s) (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)


/-- Sum of the scalar increments at the sites `0,…,l−1`. -/
def mark (u : ℝ) (l : ℕ) : Hs d :=
  ∑ j ∈ range l, increment hS R ha₁ ha u j

lemma mark_norm (u : ℝ) (l : ℕ) :
    ‖mark hS R ha₁ ha u l‖^2 =
      l * (((d:ℝ)^2-1) * rowVariance d a s / (4*d^2*rowDenom a s u^2)) := by
  rw [mark,norm_sum_sq_orth]
  · simp only [increment_norm,sum_const,card_range,nsmul_eq_mul]
  intro i _ j _ hij
  exact (last_increment hS R ha₁ ha u i).orthogonal (last_increment hS R ha₁ ha u j)
    (Int.ofNat_inj.ne.mpr hij)

lemma last_mark (u : ℝ) {l j : ℕ} (hj : j < l) (hv : Last j v) :
    ⟪v,mark hS R ha₁ ha u l⟫_ℂ = ⟪v,increment hS R ha₁ ha u j⟫_ℂ := by
  rw [mark,inner_sum,sum_eq_single_of_mem j (mem_range.mpr hj)]
  intro i _ hi
  exact hv.orthogonal (last_increment hS R ha₁ ha u i) (Int.ofNat_inj.ne.mpr hi.symm)

private lemma geometric {W : ℝ} (hw : 0 < W) (j : ℕ) :
    (∑ i ∈ range j,(1-1/W)^i) = W * (1-(1-1/W)^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,ih,pow_succ]
    field_simp
    ring

private lemma triangular {W : ℝ} (hw : 0 < W) (m : ℕ) :
    (∑ j ∈ range m,∑ i ∈ range j,(1-1/W)^(j-1-i)) =
      W * (m - W * (1-(1-1/W)^m)) := by
  have h (j : ℕ) := sum_range_reflect (fun i => (1-1/W)^i) j
  simp_rw [h,geometric hw]
  rw [←mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,geometric hw]

include hs in
lemma wick_mark (hh : qᴴ = q) (ht : trace q = 0) (u : ℝ) {b m l : ℕ} (hm : b + m ≤ l) :
    ⟪wick q b m,mark hS R ha₁ ha u l⟫_ℂ =
      (((chi q * rowVariance d a s / (d * rowDenom a s u)) *
        (m - rowDenom a s u * (1 - (1-1/rowDenom a s u)^m)) / m:ℝ):ℂ) := by
  let W := rowDenom a s u
  let γ := rowVariance d a s
  have h (j : ℕ) (hj : j ∈ range m) :
      ⟪qv (centerSquare q) ((b:ℤ)+j) + (2:ℂ) • pairs q (b:ℤ) j,mark hS R ha₁ ha u l⟫_ℂ =
        (((chi q * γ / (d*W^2)) * ∑ i ∈ range j,(1-1/W)^(j-1-i):ℝ):ℂ) := by
    have h' : b+j < l := by have := mem_range.mp hj;omega
    rw [inner_add_left,←Nat.cast_add,
        last_mark hS R ha₁ ha u h' (last_spin (trace_centerSquare hh) _),
        increment_one_site,zero_add,pairs,inner_smul_left,sum_inner,Finset.mul_sum,
        Finset.mul_sum,Complex.ofReal_sum]
    refine sum_congr rfl fun i hi => ?_
    have hir := mem_range.mp hi
    have he : (b:ℤ)+i < ((b+j:ℕ):ℤ) := by omega
    rw [←Nat.cast_add (R := ℤ) b j,last_mark hS R ha₁ ha u h' (last_pair ht he),
      increment_pair hS R ha₁ ha hh ht _ he,
      show (((b+j:ℕ):ℤ)-((b:ℤ)+i)-1).toNat = j-1-i by omega]
    dsimp only [W,γ]
    push_cast
    simp only [map_ofNat,div_eq_mul_inv,mul_inv]
    ring
  have hw : 0 < W := zero_lt_one.trans_le (rowDenom_ge ha₁ hs _)
  rw [wick_expand,inner_smul_left,sum_inner,sum_congr rfl h,←Complex.ofReal_sum,
    ←mul_sum,triangular hw]
  dsimp only [W,γ] at *
  rw [map_inv₀,Complex.conj_natCast]
  push_cast
  have hw' := Complex.ofReal_ne_zero.mpr hw.ne'
  simp only [div_eq_mul_inv,mul_inv]
  field_simp

end Kpz.ModeExclusion.Microscopic
