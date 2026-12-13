module

public import Quench.Thermal.Towers.SignedBound

/-!
# Accumulating the signed contribution

The terms at even steps can be summed before the signed matrix acts.
Subtracting the value at state zero leaves a sum of deviations. Their
bound converts a small initial moment into uniform control over the
number of steps.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

namespace Offsets

open Finset
variable (o : Offsets) {r s : ℝ} {f : ℕ → ℝ}

def partialE (f : ℕ → ℝ) (n i : ℕ) :=
  ∑ k ∈ range n, act o.E (o.iter f (2*k)) i

theorem partialE_nonneg (hf : Bound ones f) (ha : Antitone f) (n i : ℕ) :
    0 ≤ o.partialE f n i :=
  Finset.sum_nonneg fun _ _ => o.E_anti (o.iter_bounded hf _) (o.iter_anti hf ha _) _

theorem partialE_sum (hf : Bound ones f) (n i : ℕ) :
    HasSum (fun j => -o.E j i * ∑ k ∈ range n, o.gapAt f (2*k) j)
      (o.partialE f n i) := by
  refine (hasSum_sum (s := range n) fun k _ => o.E_sub (o.iter_bounded hf (2*k)) i
    (o.iter f (2*k) 0)).congr_fun fun j => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun k _ => by rw [gapAt];ring

theorem small_moment (hs : 0 < s) :
    ∃ r : ℝ, r ∈ Ioo 0 o.γ ∧ r < s := by
  refine ⟨min o.γ s / 2,⟨half_pos (lt_min o.γ_pos hs),?_⟩,?_⟩
  · exact (half_lt_self (lt_min o.γ_pos hs)).trans_le (min_le_left _ _)
  exact (half_lt_self (lt_min o.γ_pos hs)).trans_le (min_le_right _ _)

theorem partialE_bound (hs : o.Strip s) (hp : 0 < s) (hf : Bound ones f) (ha : Antitone f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n i, |o.partialE f n i| ≤ C * o.v s i := by
  obtain ⟨r,hr,hu⟩ := o.small_moment hp
  obtain ⟨A,hA,h⟩ := o.gapAt_even hr hf ha
  have hc := o.E_column hr.1.le hu hs
  obtain ⟨B,hB,hb⟩ := hc.bound
  refine ⟨A*B,mul_nonneg hA hB,fun n i => ?_⟩
  have ht := o.partialE_sum hf n i
  calc
    |o.partialE f n i| = |∑' j, -o.E j i * ∑ k ∈ range n, o.gapAt f (2*k) j| :=
      congrArg abs ht.tsum_eq.symm
    _ ≤ _ := abs_sum ht.summable
    _ ≤ ∑' j, A * |o.E j i * o.v r j| := by
      refine ht.summable.abs.tsum_le_tsum (fun j => ?_) ((hc.sum i).abs.mul_left A)
      rw [abs_mul,abs_neg,abs_of_nonneg (Finset.sum_nonneg
        (fun k _ => o.gapAt_nonneg hf ha (2*k) j)),abs_mul,
        abs_of_pos (o.v_pos (o.strip_pos hr) _),mul_left_comm A]
      exact mul_le_mul_of_nonneg_left (h j n) (abs_nonneg _)
    _ ≤ _ := by
      rw [tsum_mul_left,mul_assoc]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb i)) hA

theorem iter_weight (hr : o.Strip r) (hf : Bound (o.v r) f) (n : ℕ) :
    Bound (o.v r) (o.iter f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ((o.P_column hr).map ih).act

end Offsets

structure Compatible (o : Offsets) (ν μ : Matrix) : Prop where
  lower : Positive ν
  upper : Positive μ
  P : Intertwines o.P ν
  Q : Intertwines o.Q μ
  source : Source o ν μ

namespace Compatible

variable {o : Offsets} {ν μ : Matrix} {r s : ℝ} {f g : ℕ → ℝ}

theorem balance (h : Compatible o ν μ) (hr : o.Strip r) (hw : Moment ν (o.v r))
    (hf : Bound (o.v r) f) (hg : Bound (o.v r) g) (m n : ℕ) :
    pair ν (o.iter f m) (o.iter g n) = pair ν (o.iter f (m+n)) g := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    have hc := o.P_column hr
    have hu := o.iter_weight hr hf m
    have hv := o.iter_weight hr hg n
    rw [show o.iter g (n+1) = act o.P (o.iter g n) by rfl,
      ← h.P.pair (fun _ _ => (o.P_pos _ _).le) h.lower hw hu hv (hc.map hu) (hc.map hv),
      show m+(n+1) = m+1+n by omega]
    exact ih (m+1)

theorem accumulated (h : Compatible o ν μ) (hr : o.Strip r) (hw : Moment ν (o.v r))
    (hs : o.Strip s) (hp : 0 < s) (hu : Moment μ (o.v s)) (hf : Bound (o.v r) f)
    (hb : Bound ones f) (ha : Antitone f) (n : ℕ) :
    pair ν (o.iter f (2*n)) f =
      pair ν f f + pair μ (o.partialE f n) (act o.E f) := by
  obtain ⟨C,hC,hc⟩ := o.partialE_bound hs hp hb ha
  have he := o.E_bounded hs hp
  have ht := he.map hb
  have hd := o.P_column hr
  induction n with
  | zero => simp [pair,total,term,tensor,Offsets.partialE,Offsets.iter]
  | succ n ih =>
    have hi := o.iter_weight hr hf (2*n)
    have hj := he.map (o.iter_bounded hb (2*n))
    have h1 := h.source.pair h.lower h.upper hw hu hi hf (hd.map hi) (hd.map hf) hj ht
    have h2 := h.balance hr hw hf hf (2*n+1) 1
    rw [show 2*(n+1) = 2*n+1+1 by omega,← h2]
    change pair ν (act o.P (o.iter f (2*n))) (act o.P f) = _
    rw [h1,ih,add_assoc]
    have h3 := h.upper.test hu (show Bound (o.v s) (o.partialE f n) from ⟨C,hC,hc n⟩) ht.act
    have h4 := h.upper.test hu hj.act ht.act
    refine congrArg (pair ν f f + ·) ((h3.total_add h4).symm.trans (total_congr _ ?_))
    intro i j
    rw [tensor,tensor,tensor,Offsets.partialE,Offsets.partialE,Finset.sum_range_succ,add_mul]

end Compatible

end Quench.Tower
end
