import Kpz.ThermalOrder.Cutoffs

/-!
# A distant third charge

If the third charge is far from both members of an ordered pair, the short pairs act as one local operator and give a small contribution. The long pairs give products of three separated operators.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.ThermalState Kpz.ThermalTransport
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ} [NeZero d] {H : Obs d (n+1)} {β C κ : ℝ} {A B D : ℤ → Obs d (n+1)} {l L q : ℕ} {b b₁ : ℝ}

omit [NeZero d] in
theorem row_add (a a' : ℤ → ℂ) (A B : ℤ → Obs d (n+1)) (x : ℤ) : row (fun r => a r+a' r) A B x = row a A B x+row a' A B x := by
  rw [row,row,row,← sum_add_distrib]
  exact sum_congr rfl fun y _ => add_smul _ _ _

omit [NeZero d] in
theorem Near.right {l x : ℝ} {X : Obs d n} (h : Near l x X) : Avoid (fun i => x+l < (i.val:ℝ)) X := Avoid.mono h fun i hi => lt_of_lt_of_le (by linarith) (le_abs_self _)

omit [NeZero d] in
theorem Near.left {l x : ℝ} {X : Obs d n} (h : Near l x X) : Avoid (fun i => (i.val:ℝ) < x-l) X := Avoid.mono h fun i hi => by
  rw [abs_sub_comm]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- Two separated operators with mean zero are almost uncorrelated. -/
theorem far_mean (h : Rates H β C κ) (hA : Field H β l b A) (hB : Field H β l b B) (hb : 0 ≤ b) {x y : ℤ} (hx : 2*(l:ℝ) < |(x:ℝ)-y|) :
    ‖gibbs H β (A x*B y)‖ ≤ C*Real.exp (-(κ*(|(x:ℝ)-y|-2*l)))*b^2 := by
  have hC := h.one_le
  have hn : ‖A x‖*‖B y‖ ≤ b^2 := by
    rw [sq]
    exact mul_le_mul (hA.norm x) (hB.norm y) (norm_nonneg _) hb
  have hc : Commute (A x) (B y) := (hA.near x).commute_far (hB.near y) (by linarith)
  rcases lt_abs.mp (lt_of_le_of_lt (by positivity) hx) with h₀ | h₀
  · rw [abs_of_pos h₀] at hx ⊢
    have k := h.apart (B y) (A x) (y+l) (x-l) (by linarith) (hB.near y).right (hA.near x).left
    rw [connected,hA.mean,mul_zero,sub_zero,← hc.eq] at k
    refine k.trans ?_
    rw [mul_assoc _ ‖B y‖,mul_comm ‖B y‖,show (x:ℝ)-l-(y+l) = x-y-2*l by ring]
    exact mul_le_mul_of_nonneg_left hn (by positivity)
  · rw [abs_of_neg (by linarith)] at hx ⊢
    have k := h.apart (A x) (B y) (x+l) (y-l) (by linarith) (hA.near x).right (hB.near y).left
    rw [connected,hA.mean,zero_mul,sub_zero] at k
    refine k.trans ?_
    rw [mul_assoc _ ‖A x‖,show (y:ℝ)-l-(x+l) = -(x-y)-2*l by ring]
    exact mul_le_mul_of_nonneg_left hn (by positivity)

/-- A local operator times distant charges. -/
theorem far_pairs (h : Rates H β C κ) {U : ℤ → Obs d (n+1)} (hU : Field H β l b₁ U) (hD : Field H β l b D) (h₁ : 0 < b₁) (hb : 0 < b) {S : ℝ} (hS : 8*l < S) (F g : ℤ → ℂ)
    (hg : ∀ r, g r ≠ 0 → S ≤ |(r:ℝ)|) (hs : (n+3)^2*Real.exp (-(κ*(S/4-2*l))) ≤ 1) {α Φ : ℝ} (hα : ∀ x, ∑ y ∈ box n, ‖g (y-x)‖^2 ≤ α) (hα₀ : 0 ≤ α)
    (hΦ : ∑ x ∈ box n, ‖F x‖^2 ≤ Φ) :
    deviation H β (∑ x ∈ box n, F x•sym (U x) (around g D x)) ≤ 2*C*(l+1)^2*(b₁*b)*√(Φ*α) := by
  have he : ∑ x ∈ box n, F x•sym (U x) (around g D x) = ∑ x ∈ box n, ∑ y ∈ box n, (F x*g (y-x))•(U x*D y) := by
    refine sum_congr rfl fun x _ => ?_
    rw [around,map_sum,smul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [map_smul,smul_smul]
    by_cases h₀ : g (y-x) = 0
    · simp [h₀]
    · have hc : Commute (U x) (D y) := (hU.near x).commute_far (hD.near y) (by
        have := hg _ h₀
        rw [Int.cast_sub,abs_sub_comm] at this
        have hl : (0:ℝ) ≤ l := Nat.cast_nonneg l
        linarith)
      rw [sym_apply,← hc.eq,← two_smul ℂ,smul_smul,smul_smul]
      refine congrArg (·•(U x*D y)) ?_
      ring
  rw [he]
  exact h.pairs hU hD h₁ hb hS F (fun x y => g (y-x)) (fun x y _ hy => hg _ hy) hs hα hα₀ hΦ

/-- The part of a kernel at separations below `q`. -/
def shortPart (q : ℕ) (a : ℤ → ℂ) (r : ℤ) : ℂ := if r < q then a r else 0

/-- The part of a kernel at separations at least `q`. -/
def longPart (q : ℕ) (a : ℤ → ℂ) (r : ℤ) : ℂ := if q ≤ r then a r else 0

theorem parts (q : ℕ) (a : ℤ → ℂ) : a = fun r => shortPart q a r+longPart q a r := by
  ext r
  unfold shortPart longPart
  rcases lt_or_ge r (q:ℤ) with h | h
  · rw [ite_eq_left h,ite_eq_right (by omega),add_zero]
  · rw [ite_eq_right (by omega),ite_eq_left h,zero_add]

omit [NeZero d] in
theorem row_near {a : ℤ → ℂ} (hA : ∀ x : ℤ, Near l x (A x)) (hB : ∀ x : ℤ, Near l x (B x)) (ha : ∀ r, a r ≠ 0 → |r| ≤ q) (x : ℤ) : Near ((l+q:ℕ):ℝ) x (row a A B x) := by
  refine Near.sum _ _ fun y _ => ?_
  by_cases h : a (y-x) = 0
  · rw [h,zero_smul]
    exact Avoid.zero
  · have hq : |(y:ℝ)-x| ≤ q := by exact_mod_cast ha _ h
    exact (Avoid.mul ((hA x).mono (by push_cast; linarith [show (0:ℝ) ≤ q from Nat.cast_nonneg q])) ((hB y).move (by push_cast; linarith))).smul _

theorem window_card (n q : ℕ) (x : ℤ) : ((box n).filter fun y => |y-x| ≤ q).card ≤ 2*q+1 := by
  refine (card_le_card (t:=Icc (x-q) (x+q)) fun y hy => ?_).trans ?_
  · have := abs_le.mp (mem_filter.mp hy).2
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · rw [Int.card_Icc]
    omega

omit [NeZero d] in
theorem window_sum {M : Type*} [SeminormedAddCommGroup M] (f : ℤ → M) {t : ℝ} (x : ℤ) (ht : ∀ y, ‖f y‖ ≤ t) (hq : ∀ y, f y ≠ 0 → |y-x| ≤ q) : ‖∑ y ∈ box n, f y‖ ≤ (2*q+1)*t := by
  have h₀ : 0 ≤ t := (norm_nonneg _).trans (ht 0)
  rw [← sum_filter_of_ne (p:=fun y => |y-x| ≤ q) fun y _ hy => hq y hy]
  refine (norm_sum_le_of_le _ fun y _ => ht y).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast window_card n q x) h₀

omit [NeZero d] in
theorem row_norm {a : ℤ → ℂ} (hA : ∀ x, ‖A x‖ ≤ b) (hB : ∀ x, ‖B x‖ ≤ b) (hb : 0 ≤ b) (h₁ : ∀ r, ‖a r‖ ≤ 1) (ha : ∀ r, a r ≠ 0 → |r| ≤ q) (x : ℤ) : ‖row a A B x‖ ≤ (2*q+1)*b^2 := by
  refine window_sum _ x (fun y => ?_) fun y hy => ha _ (left_ne_zero_of_smul hy)
  rw [norm_smul]
  calc _ ≤ 1*(b*b) := mul_le_mul (h₁ _) ((norm_mul_le _ _).trans (mul_le_mul (hA x) (hB y) (norm_nonneg _) hb)) (norm_nonneg _) zero_le_one
    _ = _ := by ring

omit [NeZero d] in
theorem around_near {g : ℤ → ℂ} (hD : ∀ x : ℤ, Near l x (D x)) (hg : ∀ r, g r ≠ 0 → |r| ≤ q) (x : ℤ) : Near ((l+q:ℕ):ℝ) x (around g D x) := by
  refine Near.sum _ _ fun y _ => ?_
  by_cases h : g (y-x) = 0
  · rw [h,zero_smul]
    exact Avoid.zero
  · have hq : |(y:ℝ)-x| ≤ q := by exact_mod_cast hg _ h
    exact ((hD y).move (by push_cast; linarith)).smul _

omit [NeZero d] in
theorem around_norm {g : ℤ → ℂ} (hD : ∀ x, ‖D x‖ ≤ b) (hg₁ : ∀ r, ‖g r‖ ≤ 1) (hg : ∀ r, g r ≠ 0 → |r| ≤ q) (x : ℤ) : ‖around g D x‖ ≤ (2*q+1)*b := by
  refine window_sum _ x (fun y => ?_) fun y hy => hg _ (left_ne_zero_of_smul hy)
  rw [norm_smul]
  exact (mul_le_mul (hg₁ _) (hD y) (norm_nonneg _) zero_le_one).trans_eq (one_mul b)

end Kpz.ThermalOrder
