module

public import Quench.Thermal.Towers.Intertwine

/-!
# Weighted tests of one transition

A test may be unbounded. We require a bound on its absolute column
sums by a weight with a finite product moment. Under this condition
one can move a transition between the two indices of a product test.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

def Bound (w f : ℕ → ℝ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |f i| ≤ C * w i

def absolute (D : Matrix) (f : ℕ → ℝ) (i : ℕ) := ∑' j, |D j i * f j|

structure Column (D : Matrix) (w f : ℕ → ℝ) : Prop where
  sum : ∀ i, Summable fun j => D j i * f j
  bound : Bound w (absolute D f)

variable {ν D : Matrix} {f g w u : ℕ → ℝ}

theorem abs_sum {ι : Type*} {f : ι → ℝ} (h : Summable f) :
    |∑' i, f i| ≤ ∑' i, |f i| := by
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm h.norm

theorem Bound.self (hw : ∀ i, 0 ≤ w i) : Bound w w :=
  ⟨1,zero_le_one,fun i => by rw [abs_of_nonneg (hw i),one_mul]⟩

theorem Bound.mono (hf : Bound w f) (hg : ∀ i, |g i| ≤ |f i|) : Bound w g := by
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨C,hC,fun i => (hg i).trans (h i)⟩

theorem Bound.trans (hf : Bound w f) (hg : Bound f g) : Bound w g := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  exact ⟨D*C,mul_nonneg hD hC,fun i => (k i).trans <| by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h i)) hD⟩

theorem Bound.of_nonneg (hf : ∀ i, 0 ≤ f i) {C : ℝ} (hc : 0 ≤ C)
    (hh : ∀ i, f i ≤ C * w i) : Bound w f :=
  ⟨C,hc,fun i => by rw [abs_of_nonneg (hf i)];exact hh i⟩

theorem Bound.abs (hf : Bound w f) : Bound w (fun i => |f i|) :=
  hf.mono fun _ => (abs_abs _).le

theorem Positive.test (hν : Positive ν) (h : Moment ν w) (hf : Bound w f) (hg : Bound w g) :
    FiniteTest ν (tensor f g) := by
  obtain ⟨_,_,h1⟩ := hf
  obtain ⟨_,_,h2⟩ := hg
  exact hν.product h h1 h2

theorem Positive.moment (hν : Positive ν) (h : Moment ν w) (hf : Bound w f) :
    Moment ν f := hν.test h hf hf

theorem absolute_nonneg (D : Matrix) (f : ℕ → ℝ) (i : ℕ) : 0 ≤ absolute D f i :=
  tsum_nonneg fun _ => abs_nonneg _

theorem Column.act (h : Column D w f) : Bound w (act D f) :=
  h.bound.mono fun i => (abs_sum (h.sum i)).trans (le_abs_self _)

theorem Column.map (h : Column D w f) (hg : Bound f g) : Column D w g := by
  obtain ⟨C,hC,hf⟩ := hg
  have hb (i j : ℕ) : |D j i * g j| ≤ C * |D j i * f j| := by
    rw [abs_mul,abs_mul,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left ((hf j).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) hC)) (abs_nonneg _)
  have hs (i : ℕ) : Summable fun j => D j i * g j :=
    ((h.sum i).abs.mul_left C).of_norm_bounded fun j => by
      rw [Real.norm_eq_abs]
      exact hb i j
  refine ⟨hs,h.bound.trans (Bound.of_nonneg (absolute_nonneg _ _) hC fun i => ?_)⟩
  rw [absolute,absolute,← tsum_mul_left]
  exact (hs i).abs.tsum_le_tsum (hb i) ((h.sum i).abs.mul_left C)

theorem Column.nonneg (hD : ∀ i j, 0 ≤ D i j) (hf : ∀ i, 0 ≤ f i)
    (hs : ∀ i, Summable fun j => D j i * f j) (hb : Bound w (Quench.Tower.act D f)) :
    Column D w f := by
  refine ⟨hs,?_⟩
  have he : absolute D f = Quench.Tower.act D f := by
    funext i
    exact tsum_congr fun _ => abs_of_nonneg (mul_nonneg (hD _ _) (hf _))
  exact he.symm ▸ hb

theorem Column.admissible (h : Column D w f) (hD : ∀ i j, 0 ≤ D i j)
    (hν : Positive ν) (hw : Moment ν w) (hg : Bound w g) :
    Admissible D ν (tensor f g) := by
  refine ⟨fun i j => ((h.sum i).mul_right (g j)).congr fun k => mul_assoc _ _ _,?_⟩
  refine (hν.test hw h.bound hg.abs).congr fun i j => ?_
  rw [tensor,absolute,← tsum_mul_right,left,Quench.Tower.act]
  refine tsum_congr fun k => ?_
  rw [tensor,abs_mul,abs_mul,abs_of_nonneg (hD k i),mul_assoc]

theorem left_tensor (D : Matrix) (f g : ℕ → ℝ) :
    left D (tensor f g) = tensor (act D f) g := by
  funext i j
  rw [left,act,tensor,act,← tsum_mul_right]
  exact tsum_congr fun _ => (mul_assoc _ _ _).symm

theorem Intertwines.pair (hi : Intertwines D ν) (hD : ∀ i j, 0 ≤ D i j)
    (hν : Positive ν) (hw : Moment ν w)
    (hf : Bound w f) (hg : Bound w g) (kf : Column D w f) (kg : Column D w g) :
    pair ν (act D f) g = pair ν f (act D g) := by
  have hu := (kf.admissible hD hν hw hg).push hD hν
  have hv := (kg.admissible hD hν hw hf).push hD hν
  rw [left_tensor] at hu hv
  rw [hν.pair_symm f]
  exact hu.trans <| ((hi.positive hD hν).pair_symm f g).trans hv.symm

end Quench.Tower
end
