module

public import Squeezing.GraphSpinLocal

@[expose] public section

/-!
# Bandwidth of products and sums in total spin

The resolution by total spin turns a local selection rule into a
bandwidth estimate for arbitrary products. A term acting on at most
two sites changes total spin by at most two, regardless of its
coefficient or its location on the graph.
-/

noncomputable section
namespace Squeezing.GraphSpin
open ChainOperators HybridCasimir SpinTraces
open scoped InnerProductSpace

variable {N d e l k : ℕ} {A B : Op N}

def Band (d : ℕ) (A : Op N) : Prop :=
  ∀ ⦃l k : ℕ⦄, l+d < k ∨ k+d < l → P N l * A * P N k = 0

namespace Band

theorem mono (h : Band d A) (hle : d ≤ e) : Band e A := by
  intro l k hsep
  exact h (by omega)

theorem localOp (A : Single) (i : Fin N) : Band 1 (SpinTraces.localOp A i) := by
  intro l k hsep
  exact P_local A i hsep

theorem invariant (h : Commute (casimir N) A) : Band 0 A := by
  intro l k hsep
  rw [(P_commute l h).eq,mul_assoc,P_mul (show l ≠ k by omega),mul_zero]

theorem zero (N d : ℕ) : Band d (0:Op N) := by
  intro l k _
  rw [mul_zero,zero_mul]

theorem one (N : ℕ) : Band 0 (1:Op N) := invariant (Commute.one_right _)

theorem add (ha : Band d A) (hb : Band d B) : Band d (A+B) := by
  intro l k h
  rw [mul_add,add_mul,ha h,hb h,add_zero]

theorem sub (ha : Band d A) (hb : Band d B) : Band d (A-B) := by
  intro l k h
  rw [mul_sub,sub_mul,ha h,hb h,sub_zero]

theorem scalar (ha : Band d A) (c : ℂ) : Band d (c • A) := by
  intro l k h
  rw [GibbsSymmetry.mul_scalar,GibbsSymmetry.scalar_mul,ha h]
  apply ContinuousLinearMap.ext
  intro v
  simp

theorem sum {ι : Type*} (S : Finset ι) (f : ι → Op N) (hf : ∀ i ∈ S, Band d (f i)) :
    Band d (∑ i ∈ S, f i) := by
  intro l k h
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_eq_zero (fun i hi => hf i hi h)

theorem mul (ha : Band d A) (hb : Band e B) : Band (d+e) (A*B) := by
  intro l k h
  calc
    _ = (P N l * A) * (∑ j ∈ Finset.range (N+1), P N j) * (B*P N k) := by
      rw [P_sum,mul_one]
      simp only [mul_assoc]
    _ = 0 := by
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hv : l+d < j ∨ j+d < l
      · rw [ha hv,zero_mul]
      have hw : j+e < k ∨ k+e < j := by omega
      rw [mul_assoc,←mul_assoc (P N j),hb hw,mul_zero]

theorem pow (ha : Band d A) (m : ℕ) : Band (d*m) (A^m) := by
  induction m with
  | zero => rw [Nat.mul_zero,pow_zero]; exact one N
  | succ m ih => rw [Nat.mul_succ,pow_succ]; exact ih.mul ha

end Band

theorem P_pair (A B : Single) (i j : Fin N) (h : l+2 < k ∨ k+2 < l) :
    P N l * (localOp A i * localOp B j) * P N k = 0 :=
  ((Band.localOp A i).mul (Band.localOp B j)) h

theorem spin_label {x : Space N} {j : ℝ} (hj : 0 ≤ j) (hx : x ≠ 0)
    (he : casimir N x = ((j*(j+1):ℝ):ℂ) • x) :
    ∃ l : ℕ, 2*l ≤ N ∧ spin N l = j ∧ P N l x = x := by
  by_contra! hn
  apply hx
  rw [←P_expand x]
  apply Finset.sum_eq_zero
  intro l _
  rcases le_or_gt (2*l) N with h|h
  · by_cases hv : value N l = j*(j+1)
    · have hl := spin_nonneg h
      have hs : spin N l = j := by
        have hh : (spin N l - j)*(spin N l+j+1) = 0 := by unfold value at hv; nlinarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (by linarith))
      exact False.elim (hn l h hs (P_fixes h (by rw [he,hv])))
    exact P_kills he hv
  rw [P_zero h]
  rfl

theorem Band.inner {x y : Space N} {j q : ℝ} (h : Band d A) (hj : 0 ≤ j) (hq : 0 ≤ q)
    (hx : casimir N x = ((j*(j+1):ℝ):ℂ) • x)
    (hy : casimir N y = ((q*(q+1):ℝ):ℂ) • y) (hs : (d:ℝ) < |j-q|) : ⟪x,A y⟫_ℂ = 0 := by
  by_cases hx' : x = 0
  · simp [hx']
  by_cases hy' : y = 0
  · simp [hy']
  obtain ⟨l,_,hl,hx''⟩ := spin_label hj hx' hx
  obtain ⟨k,_,hk,hy''⟩ := spin_label hq hy' hy
  have hh : l+d < k ∨ k+d < l := by
    unfold spin at hl hk
    rcases lt_abs.mp hs with hs|hs
    · left
      exact_mod_cast (show (l:ℝ)+d < k by linarith)
    right
    exact_mod_cast (show (k:ℝ)+d < l by linarith)
  rw [←hx'',←hy'',P_hermitian]
  change ⟪x,(P N l*A*P N k) y⟫_ℂ = 0
  rw [h hh]
  simp

theorem local_band (A : Single) (i : Fin N) {x y : Space N} {j q : ℝ}
    (hj : 0 ≤ j) (hq : 0 ≤ q)
    (hx : casimir N x = ((j*(j+1):ℝ):ℂ) • x)
    (hy : casimir N y = ((q*(q+1):ℝ):ℂ) • y) (hs : 1 < |j-q|) :
    ⟪x,localOp A i y⟫_ℂ = 0 :=
  (Band.localOp A i).inner hj hq hx hy (by simpa)

theorem pair_band (A B : Single) (i k : Fin N) {x y : Space N} {j q : ℝ}
    (hj : 0 ≤ j) (hq : 0 ≤ q)
    (hx : casimir N x = ((j*(j+1):ℝ):ℂ) • x)
    (hy : casimir N y = ((q*(q+1):ℝ):ℂ) • y) (hs : 2 < |j-q|) :
    ⟪x,(localOp A i * localOp B k) y⟫_ℂ = 0 :=
  ((Band.localOp A i).mul (Band.localOp B k)).inner hj hq hx hy (by norm_num; exact hs)

end Squeezing.GraphSpin
