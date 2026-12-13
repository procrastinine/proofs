module

public import Mbl.Heisenberg.Rotation.Scalar

/-!
# Summing scalar bounds at fixed interval

At a fixed tree weight, the smallness at the leaves pays for the
ordered lists, the number of different trees, and the growth of the
secant bound. The remaining exponent gives decay in the interval
length and a summable tail in the tree weight.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Real Finset Mbl.Intervals

/-- A universal lower bound on the ratio Q/K for the long rotations. -/
def required (q : ℕ) := 2*Success.budget q 1 + q + 7000000

/-- Uniform bound on the sums at a fixed interval. -/
def decay (K : ℝ) (I : Span) := exp (-50000*K*I.len)

/-- Logarithmic bound on a single term before summing over the weight. -/
def rate (q : ℕ) (b : Grid) (K : ℝ) (I : Span) (w : ℕ) :=
  -50000*K*I.len - ((q:ℝ)*b.B+1)*w

variable {b : Grid} {I : Span} {d : Data b} {F : Corrections b}
  {q : ℕ} {C : Certificate b q} {W T K Q h : ℝ} {x y : Sample} {X : Tree b}

/-- Fixed parameters for estimates on the final rotations. -/
structure Small (q : ℕ) (b : Grid) (T K Q : ℝ) : Prop where
  count : 3 ≤ q
  length : (b.B:ℝ) ≤ T
  large : T ≤ K
  small : required q * K ≤ Q

lemma Small.one (hs : Small q b T K Q) : 1 ≤ K :=
  (show (1:ℝ) ≤ b.B by exact_mod_cast b.Bpos).trans (hs.length.trans hs.large)

lemma Small.positive (hs : Small q b T K Q) : 0 < K := zero_lt_one.trans_le hs.one

lemma Small.B (hs : Small q b T K Q) : (b.B:ℝ) ≤ K := hs.length.trans hs.large

lemma budget_linear (q : ℕ) (K : ℝ) : Success.budget q K = Success.budget q 1 * K := by
  unfold Success.budget tariff
  ring

namespace Tree

lemma Valid.rate_bound (hv : X.Valid) (hs : Small q b T K Q)
    (hp : Comparison C.toFamily d F K I x y h) (hw : X.span.Within I) (s : Config b.volume) :
    X.logSize Q (jointLoss d F x y) s + 500*K*X.nodes ≤ rate q b K X.span X.weight := by
  have hb := hv.peakLoss_bound hw hp.first hp.second hs.positive.le s
  have hw' : (X.span.len:ℝ) ≤ 121*X.weight := by exact_mod_cast hv.width
  have hn : (X.nodes:ℝ) ≤ 3*X.weight := by exact_mod_cast hv.nodes_bound
  have hq := mul_le_mul_of_nonneg_right hs.small (Nat.cast_nonneg (α := ℝ) X.weight)
  have h₁ := mul_le_mul_of_nonneg_right hs.one (Nat.cast_nonneg (α := ℝ) X.weight)
  have h₂ := mul_le_mul_of_nonneg_left hn hs.positive.le
  have h₃ := mul_le_mul_of_nonneg_left hw' hs.positive.le
  have h₄ := mul_le_mul_of_nonneg_right hs.B
    (by positivity : 0 ≤ (q:ℝ)*X.weight)
  unfold required at hq
  rw [budget_linear] at hb
  unfold logSize rate
  linarith [Nat.cast_nonneg (α := ℝ) X.weight]

lemma Valid.scalar_rate (hv : X.Valid) (hd : Prepared d W T K Q) (hs : Small q b T K Q)
    (hp : Comparison C.toFamily d F K I x y h) (hw : X.span.Within I) (s : Config b.volume) :
    Bound h 1 (rate q b K X.span X.weight) (X.scalar d F x s) (X.scalar d F y s) := by
  have hh := hv.scalar_bound hd hs.one hp hw s
  have hb := hv.rate_bound hs hp hw s
  have he := exp_le_exp.mpr ((le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) hs.positive.le) (Nat.cast_nonneg X.nodes))).trans hb)
  refine ⟨hh.left.trans he,hh.right.trans he,hh.diff.trans ?_⟩
  rw [slope,mul_comm (exp _),← exp_add,one_mul]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr hb) hp.nonneg

lemma Valid.scalar_norm (hv : X.Valid) (hd : Prepared d W T K Q) (hs : Small q b T K Q)
    (hx : Success C.toFamily d F K I x) (hw : X.span.Within I) (s : Config b.volume) :
    ‖X.scalar d F x s‖ ≤ exp (rate q b K X.span X.weight) := by
  have hp : Comparison C.toFamily d F K I x x 0 :=
    ⟨hx,hx,⟨fun _ _ => rfl,fun _ _ => rfl⟩,le_rfl,by simp,by
      intro J _ _ _ h hh _ s
      rw [sub_self,abs_zero]
      exact mul_nonneg (exp_pos _).le hh⟩
  exact (hv.scalar_rate hd hs hp hw s).left

end Tree

theorem Certificate.sum_rate (C : Certificate b q) (S : Finset (Tree b))
    (hv : ∀ X ∈ S, X.Valid) (hw : ∀ X ∈ S, X.span = I) (K : ℝ) :
    ∑ X ∈ S, exp (rate q b K I X.weight) ≤ decay K I := by
  classical
  let W := S.image Tree.weight
  have hz : 0 ∉ W := by
    intro h
    obtain ⟨X,hX,he⟩ := mem_image.mp h
    have := (hv X hX).weight_pos
    omega
  have hsum : ∑ w ∈ W, exp (-(w:ℝ)) ≤ 1 := by
    simpa using unit_sum (B := 1) le_rfl W hz
  have hsub (w : ℕ) : (S.filter fun X => X.weight = w) ⊆ C.trees I w := by
    intro X hX
    obtain ⟨hX,he⟩ := mem_filter.mp hX
    exact (C.mem _ _ X).mpr ⟨hv X hX,hw X hX,he⟩
  have hstep (w : ℕ) (_ : w ∈ W) :
      ∑ X ∈ S with X.weight = w, exp (rate q b K I X.weight) ≤ decay K I * exp (-(w:ℝ)) := by
    let L := S.filter fun X => X.weight = w
    have he : ∑ X ∈ L, exp (rate q b K I X.weight) = ∑ _X ∈ L, exp (rate q b K I w) :=
      sum_congr rfl (fun X hX => by rw [(mem_filter.mp hX).2])
    rw [he,sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_card (hsub w))).trans (C.count_trees I w)) (exp_pos _).le).trans_eq ?_
    rw [decay,← exp_add,← exp_add,rate]
    congr 1
    ring
  rw [← sum_fiberwise_of_maps_to (show ∀ X ∈ S, X.weight ∈ W from
    fun _ h => mem_image_of_mem _ h)]
  exact (sum_le_sum hstep).trans (by
    rw [← mul_sum]
    exact mul_le_of_le_one_right (exp_pos _).le hsum)

theorem Certificate.sum_bound (C : Certificate b q) (S : Finset (Tree b))
    (hv : ∀ X ∈ S, X.Valid) (hw : ∀ X ∈ S, X.span = I) (K : ℝ)
    (f : Tree b → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ X ∈ S, f X ≤ exp (rate q b K X.span X.weight) * a) :
    ∑ X ∈ S, f X ≤ decay K I * a := by
  refine le_trans (sum_le_sum hf) ?_
  have he := mul_le_mul_of_nonneg_right (C.sum_rate S hv hw K) ha
  rw [sum_mul] at he
  exact le_trans (sum_le_sum (fun X hX => le_of_eq (by rw [hw X hX]))) he

end Mbl.Heisenberg.Rotation
