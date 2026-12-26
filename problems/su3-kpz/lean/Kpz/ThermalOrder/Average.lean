import Kpz.ThermalOrder.Scale

/-!
# An average over the sizes of the cutoffs

The products of three separated operators belong to disjoint sets of distances when the cutoffs grow by a factor eight. An average over `M` sizes therefore reduces their norm by a factor `√M`.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.ThermalState Kpz.ThermalTransport
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ} [NeZero d] {ι : Type} [Fintype ι] {H₀ H : Obs d (n+1)} {β C κ : ℝ} {l L R m : ℕ} {b Φ Δ K : ℝ} {F : ℤ → ℂ} {D j : ι → ℤ → Obs d (n+1)} {c : ι × ι → ℂ}
  {z u : ℤ → Obs d (n+1)} {s : ι → ι → ℂ}

/-- A kernel at the distances between `R` and `4R`. -/
structure Shell (L R : ℕ) (k : ℤ → ℤ → ℂ) : Prop where
  norm : ∀ r s, ‖k r s‖ ≤ (R:ℝ)⁻¹
  support : ∀ r s, k r s ≠ 0 → (L:ℤ) ≤ |r| ∧ (R ≤ |r| ∨ R ≤ |s|) ∧ |r| ≤ 4*R ∧ |s| ≤ 4*R

theorem kernel_shell (hL : 1 ≤ L) (hR : 200*L ≤ R) (i : Fin 3) : Shell L R (kernel L R i) := by
  have hR₀ : 0 < R := by omega
  have hr : (R:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hR₀)
  have hr₀ : 0 ≤ (R:ℝ)⁻¹ := by positivity
  have hg (s : ℤ) (h : cutoff R (3*R) s ≠ 0) : |s| ≤ 4*R := by
    by_contra hc
    exact h (cutoff_zero (by push_cast; omega))
  have hprod (x y : ℂ) (hx : ‖x‖ ≤ (R:ℝ)⁻¹) (hy : ‖y‖ ≤ 1) : ‖x*y‖ ≤ (R:ℝ)⁻¹ := by
    rw [norm_mul]
    exact (mul_le_mul hx hy (norm_nonneg _) hr₀).trans_eq (mul_one _)
  fin_cases i
  · refine ⟨fun r s => hprod _ _ (drop_norm R R _) (cutoff_norm R _ s),fun r s h => ?_⟩
    have h₁ := drop_support hR₀ (left_ne_zero_of_mul h)
    have h₂ := hg s (right_ne_zero_of_mul h)
    have h₃ : |r| = r := abs_of_nonneg (by omega)
    rw [h₃]
    exact ⟨by omega,.inl (by omega),by omega,h₂⟩
  · refine ⟨fun r s => hprod _ _ (drop_norm R R _) (cutoff_norm R _ s),fun r s h => ?_⟩
    have h₁ := drop_support hR₀ (left_ne_zero_of_mul h)
    have h₂ := hg s (right_ne_zero_of_mul h)
    have h₃ : |r| = r := abs_of_nonneg (by omega)
    rw [h₃]
    exact ⟨by omega,.inl (by omega),by omega,h₂⟩
  · have hq (r : ℤ) (h : longPart (18*L) (positive (cutoff R R)) r ≠ 0) : 18*(L:ℤ) ≤ r ∧ r ≤ 2*R := by
      have h₁ : (18*L:ℕ) ≤ r := by
        by_contra hc
        exact h (ite_eq_right hc)
      rw [longPart,ite_eq_left h₁] at h
      have := positive_support h
      push_cast at h₁
      exact ⟨h₁,by omega⟩
    have hq₁ (r : ℤ) : ‖longPart (18*L) (positive (cutoff R R)) r‖ ≤ 1 := by
      unfold longPart
      split
      · exact positive_norm R R r
      · rw [norm_zero]
        exact zero_le_one
    refine ⟨fun r s => ?_,fun r s h => ?_⟩
    · change ‖longPart (18*L) (positive (cutoff R R)) r*change (cutoff R (3*R)) s‖ ≤ _
      rw [mul_comm]
      exact hprod _ _ (change_norm R _ s) (hq₁ r)
    · have h₁ := hq r (left_ne_zero_of_mul h)
      have h₂ := change_support hR₀ (right_ne_zero_of_mul h)
      push_cast at h₂
      have h₃ : |r| = r := abs_of_nonneg (by omega)
      rw [h₃]
      exact ⟨by omega,.inr (by omega),by omega,by omega⟩

/-- The sum of squares over a shell is bounded. -/
theorem Shell.square {k : ℤ → ℤ → ℂ} (h : Shell L R k) (hR : 0 < R) (n : ℕ) (x : ℤ) : ∑ y ∈ box n, ∑ z ∈ box n, ‖k (y-x) (z-x)‖^2 ≤ 81 := by
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have h₁ (r : ℤ) := square_sum (n:=n) (k r) (c:=(R:ℝ)⁻¹) (M:=4*R) (h.norm r) (fun s hs => by have := (h.support r s hs).2.2.2; push_cast; exact this) x
  have h₂ := window_sum (n:=n) (q:=4*R) (fun y => ∑ z ∈ box n, ‖k (y-x) (z-x)‖^2) x (fun y => by
    rw [Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
    exact h₁ (y-x)) fun y hy => by
      obtain ⟨z,-,hz⟩ := exists_ne_zero_of_sum_ne_zero hy
      have := (h.support _ _ (norm_ne_zero_iff.mp (pow_ne_zero_iff two_ne_zero |>.mp hz))).2.2.1
      push_cast
      exact this
  refine (Real.le_norm_self _).trans (h₂.trans ?_)
  push_cast
  calc _ = ((2*(4*(R:ℝ))+1)*(R:ℝ)⁻¹)^2 := by ring
    _ ≤ 9^2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
      linarith
    _ = 81 := by norm_num

/-- Numbers of which at most one is nonzero. -/
theorem lonely_sum {J : Type*} (t : Finset J) (v : J → ℂ) (h : ∀ i ∈ t, ∀ j ∈ t, v i ≠ 0 → v j ≠ 0 → i = j) : ‖∑ i ∈ t, v i‖^2 ≤ ∑ i ∈ t, ‖v i‖^2 := by
  by_cases h₀ : ∃ i ∈ t, v i ≠ 0
  · obtain ⟨i,hi,hv⟩ := h₀
    rw [sum_eq_single_of_mem i hi fun j hj hne => by_contra fun hc => hne (h j hj i hi hc hv)]
    exact single_le_sum (f:=fun i => ‖v i‖^2) (fun _ _ => sq_nonneg _) hi
  · push Not at h₀
    rw [sum_eq_zero h₀,norm_zero]
    simpa using sum_nonneg fun i _ => sq_nonneg _

/-- An average of kernels on disjoint shells. -/
theorem average_square {M : ℕ} (hM : 0 < M) {k : ℕ → ℤ → ℤ → ℂ} (hR : 0 < R) (hk : ∀ h < M, Shell L (8^h*R) (k h)) (n : ℕ) (x : ℤ) :
    ∑ y ∈ box n, ∑ z ∈ box n, ‖∑ h ∈ range M, (M:ℂ)⁻¹*k h (y-x) (z-x)‖^2 ≤ 81/M := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have h₁ (r s : ℤ) : ‖∑ h ∈ range M, (M:ℂ)⁻¹*k h r s‖^2 ≤ (M:ℝ)⁻¹^2*∑ h ∈ range M, ‖k h r s‖^2 := by
    rw [← mul_sum,norm_mul,mul_pow,norm_inv,Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left (lonely_sum _ _ fun a ha b hb h₁ h₂ => ?_) (by positivity)
    have key (a b : ℕ) (ha : a < M) (hb : b < M) (h₁ : k a r s ≠ 0) (h₂ : k b r s ≠ 0) : ¬a < b := fun hab => by
      have e₁ := (hk a ha).support r s h₁
      have e₂ := (hk b hb).support r s h₂
      have e₃ : 8^(a+1)*R ≤ 8^b*R := Nat.mul_le_mul_right R (Nat.pow_le_pow_right (by norm_num) hab)
      have e₄ : 0 < 8^a*R := by positivity
      rw [pow_succ,mul_assoc,mul_comm 8 R,← mul_assoc] at e₃
      generalize 8^a*R = A at *
      generalize 8^b*R = B at *
      omega
    exact le_antisymm (not_lt.mp (key b a (mem_range.mp hb) (mem_range.mp ha) h₂ h₁)) (not_lt.mp (key a b (mem_range.mp ha) (mem_range.mp hb) h₁ h₂))
  calc _ ≤ ∑ y ∈ box n, ∑ z ∈ box n, (M:ℝ)⁻¹^2*∑ h ∈ range M, ‖k h (y-x) (z-x)‖^2 := sum_le_sum fun y _ => sum_le_sum fun z _ => h₁ _ _
    _ = (M:ℝ)⁻¹^2*∑ h ∈ range M, ∑ y ∈ box n, ∑ z ∈ box n, ‖k h (y-x) (z-x)‖^2 := by
      simp only [← mul_sum]
      congr 1
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_comm]
    _ ≤ (M:ℝ)⁻¹^2*∑ h ∈ range M, 81 := mul_le_mul_of_nonneg_left (sum_le_sum fun h hh => (hk h (mem_range.mp hh)).square (by positivity) n x) (by positivity)
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      field_simp

omit [NeZero d] in
theorem cubic_average (F : ℤ → ℂ) (k : ℕ → ℤ → ℤ → ℂ) (A B D : ℤ → Obs d (n+1)) (M : ℕ) :
    (M:ℂ)⁻¹•∑ h ∈ range M, cubic L F (k h) A B D = cubic L F (fun r s => ∑ h ∈ range M, (M:ℂ)⁻¹*k h r s) A B D := by
  unfold cubic
  simp only [smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum,sum_smul]
  refine sum_congr rfl fun h _ => ?_
  rw [smul_smul]
  refine congrArg (·•(A x*B y*D z)) ?_
  ring

namespace Window
variable (w : Window H β C κ l L R F Φ Δ)
include w

/-- The norm of a sum of products of three separated operators. -/
theorem cubic_size {A B D : ℤ → Obs d (n+1)} (hA : Field H β l b A) (hB : Field H β l b B) (hD : Field H β l b D) (hb : 0 < b) (k : ℤ → ℤ → ℂ) (hk : ∀ r s, k r s ≠ 0 → (L:ℤ) ≤ |r|)
    {α : ℝ} (hα : ∀ x, ∑ y ∈ box n, ∑ z ∈ box n, ‖k (y-x) (z-x)‖^2 ≤ α) (hα₀ : 0 ≤ α) : deviation H β (cubic L F k A B D) ≤ 2*C*(l+1)^3*b^3*√(Φ*α) := by
  have hC := w.rates.one_le
  let S := (box n ×ˢ (box n ×ˢ box n)).filter fun p : ℤ × ℤ × ℤ => p.2.2 ∈ far n L p.1 p.2.1
  let a (p : ℤ × ℤ × ℤ) := F p.1*k (p.2.1-p.1) (p.2.2-p.1)
  have he : cubic L F k A B D = ∑ p ∈ S, a p•(A p.1*B p.2.1*D p.2.2) := by
    rw [sum_filter,sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_product]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_filter]
    refine sum_congr (ext fun z => ?_) fun _ _ => rfl
    simp only [far,mem_filter]
    tauto
  have ht := w.rates.triple hA hB hD hb (S:=L) (by exact_mod_cast w.separate) S a (fun p hp hne => by
    have h₁ := (mem_filter.mp (mem_filter.mp hp).2).2
    have h₂ := hk _ _ (right_ne_zero_of_mul hne)
    refine ⟨?_,?_,?_⟩
    · rw [← Int.cast_abs]
      rw [abs_sub_comm] at h₂
      exact_mod_cast h₂
    · rw [← Int.cast_abs,abs_sub_comm]
      exact_mod_cast h₁.1
    · rw [← Int.cast_abs,abs_sub_comm]
      exact_mod_cast h₁.2) (by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (w.exponential_one le_rfl (m:=3) le_rfl)
    have h := card_filter_le (box n ×ˢ (box n ×ˢ box n)) fun p : ℤ × ℤ × ℤ => p.2.2 ∈ far n L p.1 p.2.1
    rw [card_product,card_product,box_card] at h
    calc _ ≤ (((n+3)*((n+3)*(n+3)):ℕ):ℝ) := by exact_mod_cast h
      _ = _ := by push_cast; ring)
  rw [he]
  refine ht.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
  calc _ ≤ ∑ p ∈ box n ×ˢ (box n ×ˢ box n), ‖a p‖^2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ = ∑ x ∈ box n, ‖F x‖^2*∑ y ∈ box n, ∑ z ∈ box n, ‖k (y-x) (z-x)‖^2 := by
      rw [sum_product]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_product,mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun z _ => by rw [norm_mul,mul_pow]
    _ ≤ ∑ x ∈ box n, ‖F x‖^2*α := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hα x) (sq_nonneg _)
    _ = (∑ x ∈ box n, ‖F x‖^2)*α := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right w.total hα₀

theorem cubics_size (hP : Pairing H₀ H β l b D j c z u m) (hb : 1 ≤ b) (e : ι) (k : Fin 3 → ℤ → ℤ → ℂ) (hk : ∀ i r s, k i r s ≠ 0 → (L:ℤ) ≤ |r|)
    {α : ℝ} (hα : ∀ i x, ∑ y ∈ box n, ∑ z ∈ box n, ‖k i (y-x) (z-x)‖^2 ≤ α) (hα₀ : 0 ≤ α) :
    deviation H β (cubics L F k D j c e) ≤ Fintype.card (ι × ι)*(8*C*(l+1)^3*b^4)*√(Φ*α) := by
  have hH := w.rates.herm
  have hC := w.rates.one_le
  have hb₀ : 0 < b := by linarith
  refine (dev_sum hH _ _).trans ((sum_le_sum (g:=fun _ => b*(4*(2*C*(l+1)^3*b^3*√(Φ*α)))) fun p _ => ?_).trans_eq ?_)
  · rw [dev_smul hH]
    refine mul_le_mul (hP.coefficient p) ?_ (dev_nonneg _ _ _) hb₀.le
    have h₁ := w.cubic_size (hP.current p.1) (hP.spin p.2) (hP.spin e) hb₀ (k 0) (hk 0) (hα 0) hα₀
    have h₂ := w.cubic_size (hP.spin p.1) (hP.current p.2) (hP.spin e) hb₀ (k 1) (hk 1) (hα 1) hα₀
    have h₃ := w.cubic_size (hP.shifted p.1) (hP.spin p.2) (hP.spin e) hb₀ (k 2) (hk 2) (hα 2) hα₀
    have h₄ := w.cubic_size (hP.spin p.1) (hP.spin p.2) (hP.current e) hb₀ (k 2) (hk 2) (hα 2) hα₀
    refine (dev_sub hH _ _).trans ((add_le_add ((deviation_sum _ _ _ _ hH).trans (add_le_add ((dev_sub hH _ _).trans (add_le_add h₁ h₂)) h₃)) h₄).trans_eq ?_)
    ring
  · rw [sum_const,card_univ,nsmul_eq_mul]
    ring

end Window

theorem Balance.mono {R' : ℕ} (h : Balance H β κ l L R D j s K) (hR : R ≤ R') : Balance H β κ l L R' D j s K :=
  ⟨fun i e x h₁ h₂ => h.neutral i e x (by omega) (by omega),fun i e x h₁ h₂ => h.shifted i e x (by omega) (by omega),fun i e x h₁ h₂ => h.static i e x (by omega) (by omega),h.bounded⟩

/-- Each term of the primitive is a bounded operator on the sites near its position. -/
theorem primitive_local (hP : Pairing H₀ H β l b D j c z u m) (hH : Hᴴ = H) (hb : 1 ≤ b) (R : ℕ) (e : ι) : ∃ X : ℤ → Obs d (n+1), primitive H β R F D c z e = ∑ x ∈ box n, F x•X x ∧
    (∀ x : ℤ, Near ((l+4*R:ℕ):ℝ) x (X x)) ∧ ∀ x, ‖X x‖ ≤ 2*(1+Fintype.card (ι × ι))*(8*R+1)^2*b^4 := by
  have hb₀ : 0 < b := by linarith
  have hf (r : ℤ) (h : positive (cutoff R R) r ≠ 0) : |r| ≤ (2*R:ℕ) := by
    have := positive_support h
    rw [abs_of_nonneg (by omega)]
    push_cast
    omega
  have hg (r : ℤ) (h : cutoff R (3*R) r ≠ 0) : |r| ≤ (4*R:ℕ) := by
    by_contra hc
    exact h (cutoff_zero (by push_cast at hc ⊢; omega))
  refine ⟨fun x => sym (centered H β (mixed c z (positive (cutoff R R)) (fun p => D p.1) (fun p => D p.2) x)) (around (cutoff R (3*R)) (D e) x),rfl,fun x => ?_,fun x => ?_⟩
  · have h₁ := (mixed_near (c:=c) (u:=z) (A:=fun p : ι × ι => D p.1) (B:=fun p => D p.2) (fun x => (hP.correction x).1) (fun p => (hP.spin p.1).near) (fun p => (hP.spin p.2).near) hf x).centered H β
    have h₂ := around_near (hP.spin e).near hg x
    have h₃ : ((l+2*R:ℕ):ℝ) ≤ ((l+4*R:ℕ):ℝ) := by exact_mod_cast (by omega : l+2*R ≤ l+4*R)
    exact Near.sym (Near.mono h₁ h₃) h₂
  · have n₁ (p : ι × ι) (x : ℤ) : ‖D p.1 x‖ ≤ b := (hP.spin p.1).norm x
    have n₂ (p : ι × ι) (x : ℤ) : ‖D p.2 x‖ ≤ b := (hP.spin p.2).norm x
    have n₃ (x : ℤ) : ‖z x‖ ≤ b := (hP.correction x).2
    have h₁ : ‖mixed c z (positive (cutoff R R)) (fun p => D p.1) (fun p => D p.2) x‖ ≤ b+Fintype.card (ι × ι)*((2*(2*R:ℕ)+1)*b^3) := mixed_norm hb₀.le hP.coefficient n₃ n₁ n₂ (positive_norm R R) hf x
    have h₂ := around_norm (hP.spin e).norm (cutoff_norm R (3*R)) hg x
    have hN : (0:ℝ) ≤ Fintype.card (ι × ι) := Nat.cast_nonneg _
    have hR : (0:ℝ) ≤ R := Nat.cast_nonneg R
    have h₃ : b+Fintype.card (ι × ι)*((2*(2*R:ℕ)+1)*b^3) ≤ (1+Fintype.card (ι × ι))*(8*R+1)*b^3 := by
      have e₁ : b ≤ b^3 := le_self_pow₀ hb (by norm_num)
      have e₂ : b^3 ≤ (8*R+1)*b^3 := le_mul_of_one_le_left (by positivity) (by linarith)
      have e₃ : (2*((2*R:ℕ):ℝ)+1)*b^3 ≤ (8*R+1)*b^3 := mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
      have e₄ := mul_le_mul_of_nonneg_left e₃ hN
      linarith
    refine (sym_norm _ _).trans ((mul_le_mul ((centered_norm hH _).trans (mul_le_mul_of_nonneg_left (h₁.trans h₃) (by norm_num))) h₂ (norm_nonneg _) (by positivity)).trans_eq ?_)
    push_cast
    ring

/-- The total current is a time derivative up to an error that decreases with the number of cutoff sizes. -/
theorem averaged (hc : Commute H H₀) {M : ℕ} (hM : 0 < M) (w : ∀ h < M, Window H β C κ l L (8^h*R) F Φ Δ) (hP : Pairing H₀ H β l b D j c z u m) (hB : Balance H β κ l L R D j s K) (hb : 1 ≤ b) (hK : 0 ≤ K)
    (hm : m ≤ 5*R) (e : ι) : ∃ W : Obs d (n+1),
    deviation H β (dot H₀ W-∑ p : ι × ι, (2*c p*s p.2 e)•∑ x ∈ box n, F x•j p.1 x) ≤
      totalCost C b K (Fintype.card (ι × ι))*(L^3*√(Φ/R)+tail κ l n L+(8^M*R:ℕ)^3*Δ)+Fintype.card (ι × ι)*(72*C*(l+1)^3*b^4)*√(Φ/M) ∧
    deviation H β W ≤ 432*C*(1+5*Fintype.card (ι × ι))*b^4*((8^M*R:ℕ)^3*√Φ) ∧
    Avoid (fun i => ∀ x, F x ≠ 0 → ((l+4*(8^M*R):ℕ):ℝ) < |(i.val:ℝ)-x|) W ∧ ‖W‖ ≤ (n+3)*(2*(1+Fintype.card (ι × ι))*(8*(8^M*R:ℕ)+1)^2*b^4) := by
  have w₀ := w 0 hM
  rw [pow_zero,one_mul] at w₀
  have hH := w₀.rates.herm
  have hC := w₀.rates.one_le
  have hR := w₀.R_pos
  have hb₀ : 0 < b := by linarith
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hRM (h : ℕ) (hh : h < M) : R ≤ 8^h*R ∧ 8^h*R ≤ 8^M*R := ⟨Nat.le_mul_of_pos_left R (by positivity),Nat.mul_le_mul_right R (Nat.pow_le_pow_right (by norm_num) hh.le)⟩
  let W (h : ℕ) := primitive H β (8^h*R) F D c z e
  let I := ∑ p : ι × ι, (2*c p*s p.2 e)•∑ x ∈ box n, F x•j p.1 x
  let Z (h : ℕ) := cubics L F (kernel L (8^h*R)) D j c e
  let E := L^3*√(Φ/R)+tail κ l n L+(8^M*R:ℕ)^3*Δ
  have hE (h : ℕ) (hh : h < M) : error κ l n L (8^h*R) Φ Δ ≤ E := by
    have hΦ := w₀.sum_nonneg'
    have hΔ := w₀.nonneg
    have h₁ : (R:ℝ) ≤ ((8^h*R:ℕ):ℝ) := by exact_mod_cast (hRM h hh).1
    have h₂ : ((8^h*R:ℕ):ℝ) ≤ ((8^M*R:ℕ):ℝ) := by exact_mod_cast (hRM h hh).2
    have hR' : (0:ℝ) < R := by exact_mod_cast hR
    unfold error
    simp only [E]
    gcongr
  have hT : 0 ≤ totalCost C b K (Fintype.card (ι × ι)) := by
    unfold totalCost pairCost
    positivity
  have k (h : ℕ) (hh : h < M) : deviation H β (dot H₀ (W h)-I-Z h) ≤ totalCost C b K (Fintype.card (ι × ι))*E :=
    ((w h hh).derivative hc hP (hB.mono (hRM h hh).1) hb hK (hm.trans (Nat.mul_le_mul_left 5 (hRM h hh).1)) e).trans (mul_le_mul_of_nonneg_left (hE h hh) hT)
  have mean {v : ℕ → Obs d (n+1)} {t : ℝ} (hv : ∀ h < M, deviation H β (v h) ≤ t) : deviation H β ((M:ℂ)⁻¹•∑ h ∈ range M, v h) ≤ t := by
    rw [dev_smul hH,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hM']
    refine (dev_sum hH _ _).trans ((sum_le_sum fun h hh => hv h (mem_range.mp hh)).trans_eq ?_)
    rw [sum_const,card_range,nsmul_eq_mul]
  have hl (h : ℕ) := primitive_local (F:=F) hP hH hb (8^h*R) e
  refine ⟨(M:ℂ)⁻¹•∑ h ∈ range M, W h,?_,mean fun h hh => ((w h hh).primitive_size hP hb e).trans ?_,(Avoid.sum _ _ fun h hh => ?_).smul _,?_⟩
  · let k' : Fin 3 → ℤ → ℤ → ℂ := fun i r t => ∑ h ∈ range M, (M:ℂ)⁻¹*kernel L (8^h*R) i r t
    have hZ : (M:ℂ)⁻¹•∑ h ∈ range M, Z h = cubics L F k' D j c e := by
      simp only [Z,cubics]
      rw [sum_comm,smul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [← smul_sum,smul_comm]
      refine congrArg _ ?_
      simp only [sum_add_distrib,sum_sub_distrib,smul_add,smul_sub,cubic_average]
      rfl
    have hs (h : ℕ) (hh : h < M) (i : Fin 3) := kernel_shell (w h hh).L_one (w h hh).wide i
    have hz := w₀.cubics_size hP hb e k' (fun i r t hne => by
      obtain ⟨h,hh,hne⟩ := exists_ne_zero_of_sum_ne_zero hne
      exact ((hs h (mem_range.mp hh) i).support r t (right_ne_zero_of_mul hne)).1) (α:=81/M) (fun i x => average_square hM hR (fun h hh => hs h hh i) n x) (by positivity)
    have he : dot H₀ ((M:ℂ)⁻¹•∑ h ∈ range M, W h)-I = (M:ℂ)⁻¹•∑ h ∈ range M, (dot H₀ (W h)-I-Z h)+cubics L F k' D j c e := by
      rw [← hZ,map_smul,map_sum]
      simp only [sum_sub_distrib,smul_sub,sum_const,card_range]
      rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ (by exact_mod_cast hM.ne'),one_smul]
      abel
    change deviation H β (dot H₀ ((M:ℂ)⁻¹•∑ h ∈ range M, W h)-I) ≤ _
    rw [he]
    refine (deviation_sum _ _ _ _ hH).trans (add_le_add (mean k) (hz.trans (le_of_eq ?_)))
    rw [show Φ*(81/(M:ℝ)) = 9^2*(Φ/M) by ring,Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]
    ring
  · have h₂ : ((8^h*R:ℕ):ℝ) ≤ ((8^M*R:ℕ):ℝ) := by exact_mod_cast (hRM h hh).2
    gcongr
  · obtain ⟨X,hX,hn,-⟩ := hl h
    rw [show W h = _ from hX]
    refine Avoid.sum _ _ fun x _ => ?_
    by_cases h₀ : F x = 0
    · rw [h₀,zero_smul]
      exact Avoid.zero
    · refine ((hn x).mono (l':=((l+4*(8^M*R):ℕ):ℝ)) ?_).smul (F x) |>.mono fun i hi => hi x h₀
      exact_mod_cast (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (hRM h (mem_range.mp hh)).2) l)
  · rw [norm_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hM']
    refine (norm_sum_le_of_le _ fun h hh => ?_).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])
    obtain ⟨X,hX,-,hn⟩ := hl h
    rw [show W h = _ from hX]
    refine (norm_sum_le_of_le _ fun x _ => ?_).trans_eq (by rw [sum_const,nsmul_eq_mul,box_card,Nat.cast_add,Nat.cast_ofNat])
    rw [norm_smul]
    have h₂ : ((8^h*R:ℕ):ℝ) ≤ ((8^M*R:ℕ):ℝ) := by exact_mod_cast (hRM h (mem_range.mp hh)).2
    refine (mul_le_mul (w₀.weight x) (hn x) (norm_nonneg _) zero_le_one).trans ?_
    rw [one_mul]
    gcongr

end Kpz.ThermalOrder
