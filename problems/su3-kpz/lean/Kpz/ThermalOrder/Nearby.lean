import Kpz.ThermalOrder.Average

/-!
# An ordered pair times a third charge near the pair

A cutoff sum of ordered pairs is multiplied by a third charge near the pair. The product consists of three separated operators and of the two contractions with the third charge, up to small errors. This gives a
sharp bound for the primitive and the leading form of the term with the gradient of the weights.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.ThermalState Kpz.ThermalTransport
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ} [NeZero d] {J : Type} [Fintype J] {H₀ H : Obs d (n+1)} {β C κ : ℝ} {l L R : ℕ} {b Φ Δ K : ℝ} {F : ℤ → ℂ} {c : J → ℂ} {z : ℤ → Obs d (n+1)} {A B : J → ℤ → Obs d (n+1)} {D : ℤ → Obs d (n+1)}

/-- The coefficients of the pairs that are not short. -/
def long (L R : ℕ) : ℤ → ℂ := longPart (18*L) (positive (cutoff R R))

/-- The two contractions of a pair with a third charge. -/
def contraction (F a : ℤ → ℂ) (u v : ℂ) (A B : ℤ → Obs d (n+1)) : Obs d (n+1) := ∑ x ∈ box n, ∑ y ∈ box n, (F x*a (y-x))•(u•B y+v•A x)

namespace Window
variable (w : Window H β C κ l L R F Φ Δ)
include w

omit [Fintype J] in
/-- Long pairs and a charge near the pair. -/
theorem inner_pair (hb : 1 ≤ b) {A B : ℤ → Obs d (n+1)} (hA : Field H β l b A) (hB : Field H β l b B) (hD : Field H β l b D) (g : ℤ → ℂ) (hg₁ : ∀ r, ‖g r‖ ≤ 1) (hg : ∀ s : ℤ, |s|+1 ≤ 3*R → g s = 1)
    (hK : 0 ≤ K) {u v : ℂ} (hu : ∀ x : ℤ, R ≤ x → x+R ≤ n → ‖gibbs H β (merge L A D x)-u‖ ≤ K*tail κ l n L/(n+3)^2)
    (hv : ∀ x : ℤ, R ≤ x → x+R ≤ n → ‖gibbs H β (merge L B D x)-v‖ ≤ K*tail κ l n L/(n+3)^2) :
    deviation H β (∑ x ∈ box n, F x•sym (row (long L R) A B x-gibbs H β (row (long L R) A B x)•1) (around g D x)-cubic L F (fun r s => long L R r*g s) A B D-contraction F (long L R) u v A B) ≤
      (500*C*b^3+2*K*b)*(L^3*√(Φ*R)+tail κ l n L) := by
  have hC := w.rates.one_le
  have hL := w.L_one
  have hR := w.R_pos
  have hw := w.wide
  have hlL := w.separate
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hl : 8*(l:ℝ) < L := by exact_mod_cast hlL
  have hl₀ : (0:ℝ) ≤ l := Nat.cast_nonneg l
  have ht := tail_pos κ l n L
  obtain ⟨-,ha,ha₁⟩ := cutoff_parts R L
  have hsa (r : ℤ) (h : long L R r ≠ 0) : |r| = r := abs_of_nonneg (by have := ha r h; omega)
  have k := contract_bound (n:=n) w.rates hA hB hD hb (by omega) F (long L R) g 1 w.weight ha₁ hg₁
    (fun r h => by rw [hsa r h]; have := ha r h; omega) (fun r h s hsr => hg s (by
      have h₁ := ha r h
      rcases hsr with h₂ | h₂
      · omega
      · have h₃ : |s| ≤ |s-r|+|r| := by simpa using abs_add_le (s-r) r
        rw [hsa r h] at h₃
        omega)) (S:=18*L) (by push_cast; linarith) (fun r h => by
      have h₁ := ha r h
      have : (18*L:ℤ) ≤ |r| := by rw [hsa r h]; omega
      exact_mod_cast this) (w.exponential_one (by push_cast; linarith) (by norm_num)) (α:=7*R) (fun x => by
      refine (square_sum (n:=n) (long L R) (c:=1) (M:=2*R) ha₁ (fun r h => by rw [hsa r h]; have := ha r h; push_cast; omega) x).trans ?_
      push_cast
      linarith) (by positivity) w.total (τ:=C*b^2*Real.exp (-(κ*((L:ℝ)/4-2*l)))) (σ:=K*tail κ l n L/(n+3)^2) (by positivity) (by positivity)
      (fun x y h => w.pair_mean hA hB (by linarith) (by rw [hsa _ h]; have := ha _ h; omega))
      (fun x h => hu x (by have := w.room x h; omega) (by have := w.room x h; omega))
      (fun x y h h' => hv y (by have := w.room x h; have := ha _ h'; omega) (by have := w.room x h; have := ha _ h'; omega))
  rw [one_smul,norm_one,one_mul] at k
  exact k.trans (middle_bound w.L_one (Nat.cast_nonneg R) (by have := w.separate; omega) hC (by linarith) hK)

omit [Fintype J] in
/-- A local operator and a charge at distance up to `4R`. -/
theorem inner_local (hb : 0 < b) {M : ℝ} (hM : 0 < M) {U : ℤ → Obs d (n+1)} (hU : Field H β (l+18*L) (M*L) U) (hD : Field H β l b D) (g : ℤ → ℂ)
    (hg₁ : ∀ r, ‖g r‖ ≤ 1) (hg : ∀ r, g r ≠ 0 → |r| ≤ 4*R+1) : deviation H β (∑ x ∈ box n, F x•sym (U x) (around g D x)) ≤ 234000*C*M*b*(L^3*√(Φ*R)) := by
  have hC := w.rates.one_le
  have hL := w.L_one
  have hR := w.R_pos
  have hw := w.wide
  have hlL := w.separate
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hw' : 200*(L:ℝ) ≤ R := by exact_mod_cast hw
  have hR' : (200:ℝ) ≤ R := by linarith
  have hl : 8*(l:ℝ) < L := by exact_mod_cast hlL
  have hl₀ : (0:ℝ) ≤ l := Nat.cast_nonneg l
  have hΦ := w.sum_nonneg'
  let g₁ : ℤ → ℂ := fun r => if |r| < 160*L then g r else 0
  let g₂ : ℤ → ℂ := fun r => if |r| < 160*L then 0 else g r
  have hg₀ (r : ℤ) : g r = g₁ r+g₂ r := by
    simp only [g₁,g₂]
    split <;> simp
  have n₁ (r : ℤ) : ‖g₁ r‖ ≤ 1 := by
    simp only [g₁]
    split
    · exact hg₁ r
    · rw [norm_zero]; exact zero_le_one
  have n₂ (r : ℤ) : ‖g₂ r‖ ≤ 1 := by
    simp only [g₂]
    split
    · rw [norm_zero]; exact zero_le_one
    · exact hg₁ r
  have s₁ (r : ℤ) (h : g₁ r ≠ 0) : |r| ≤ (160*L:ℕ) := by
    by_contra hc
    exact h (ite_eq_right (by push_cast at hc; omega))
  have s₂ (r : ℤ) (h : g₂ r ≠ 0) : 160*(L:ℤ) ≤ |r| ∧ |r| ≤ 4*R+1 := by
    have h₁ : ¬|r| < 160*L := fun hc => h (ite_eq_left hc)
    simp only [g₂,ite_eq_right h₁] at h
    exact ⟨not_lt.mp h₁,hg r h⟩
  have hsplit (x : ℤ) : around g D x = around g₁ D x+around g₂ D x := by
    unfold around
    rw [← sum_add_distrib]
    exact sum_congr rfl fun z _ => by rw [← add_smul,← hg₀]
  have k := far_pairs (n:=n) w.rates hU (hD.mono (l' := l+18*L) (Nat.le_add_right _ _) le_rfl) (by positivity) hb (S:=160*L) (by push_cast; linarith) F g₂
    (fun r h => by exact_mod_cast (s₂ r h).1) (w.exponential_one (by push_cast; linarith) (by norm_num)) (α:=9*R) (fun x => by
      refine (square_sum (n:=n) g₂ (c:=1) (M:=4*R+1) n₂ (fun r h => by have := s₂ r h; push_cast; omega) x).trans ?_
      push_cast
      linarith) (by positivity) w.total
  let Y : ℤ → Obs d (n+1) := fun x => sym (U x) (around g₁ D x)
  have hY (x : ℤ) : Near ((l+178*L:ℕ):ℝ) x (Y x) := by
    refine Near.sym ((hU.near x).mono ?_) ((around_near hD.near s₁ x).mono ?_) <;> push_cast <;> linarith
  have nY (x : ℤ) : ‖Y x‖ ≤ 321*M*b*L^2 := by
    refine (sym_norm _ _).trans ((mul_le_mul (hU.norm x) (around_norm hD.norm n₁ s₁ x) (norm_nonneg _) (by positivity)).trans ?_)
    push_cast
    have : 2*(160*(L:ℝ))+1 ≤ 321*L := by linarith
    calc _ ≤ M*L*(321*L*b) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hb.le) (by positivity)
      _ = _ := by ring
  have k' := w.rates.locals hY (by positivity) nY (box n) F
  have e : ∑ x ∈ box n, F x•sym (U x) (around g D x) = ∑ x ∈ box n, F x•Y x+∑ x ∈ box n, F x•sym (U x) (around g₂ D x) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [hsplit,map_add,smul_add]
  rw [e]
  have h₁ : √(Φ*(9*R)) = 3*√(Φ*R) := by
    rw [show Φ*(9*(R:ℝ)) = 3^2*(Φ*R) by ring,Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]
  have h₂ : (((l+18*L:ℕ):ℝ)+1)^2 ≤ (20*L)^2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    push_cast
    linarith
  have h₃ : √(∑ x ∈ box n, ‖F x‖^2) ≤ √(Φ*R) := Real.sqrt_le_sqrt (w.total.trans (le_mul_of_one_le_right hΦ (by linarith)))
  have h₄ : ((l+178*L:ℕ):ℝ)+1 ≤ 180*L := by push_cast; linarith
  rw [h₁] at k
  refine (deviation_sum _ _ _ _ w.rates.herm).trans ((add_le_add k' k).trans ?_)
  have h₅ : 4*C*((l+178*L:ℕ)+1)*(321*M*b*L^2)*√(∑ x ∈ box n, ‖F x‖^2) ≤ 4*C*(180*L)*(321*M*b*L^2)*√(Φ*R) := by gcongr
  have h₆ : 2*C*((l+18*L:ℕ)+1)^2*(M*L*b)*(3*√(Φ*R)) ≤ 2*C*(20*L)^2*(M*L*b)*(3*√(Φ*R)) := by gcongr
  have h₇ : 0 ≤ C*M*b*(L^3*√(Φ*R)) := by positivity
  nlinarith

/-- A constant for a pair and a nearby charge. -/
def _root_.Kpz.ThermalOrder.nearCost (C b K : ℝ) (N : ℕ) : ℝ := 234000*C*((2+74*N)*b^3)*b+N*(b*(500*C*b^3+2*K*b))

/-- **A local operator plus ordered pairs, times a charge near the pair.** -/
theorem nearby (hb : 1 ≤ b) (hc : ∀ i, ‖c i‖ ≤ b) (hu : ∀ x : ℤ, Near l x (z x)) (hu' : ∀ x, ‖z x‖ ≤ b) (hA : ∀ i, Field H β l b (A i)) (hB : ∀ i, Field H β l b (B i)) (hD : Field H β l b D)
    (g : ℤ → ℂ) (hg₁ : ∀ r, ‖g r‖ ≤ 1) (hg : ∀ s : ℤ, |s|+1 ≤ 3*R → g s = 1) (hg₂ : ∀ r, g r ≠ 0 → |r| ≤ 4*R+1) (hK : 0 ≤ K) {u v : J → ℂ}
    (hm : ∀ i, ∀ x : ℤ, R ≤ x → x+R ≤ n → ‖gibbs H β (merge L (A i) D x)-u i‖ ≤ K*tail κ l n L/(n+3)^2) (hm' : ∀ i, ∀ x : ℤ, R ≤ x → x+R ≤ n → ‖gibbs H β (merge L (B i) D x)-v i‖ ≤ K*tail κ l n L/(n+3)^2) :
    deviation H β (∑ x ∈ box n, F x•sym (centered H β (mixed c z (positive (cutoff R R)) A B x)) (around g D x)-∑ i, c i•cubic L F (fun r s => long L R r*g s) (A i) (B i) D-∑ i, c i•contraction F (long L R) (u i) (v i) (A i) (B i)) ≤
      nearCost C b K (Fintype.card J)*(L^3*√(Φ*R)+tail κ l n L) := by
  have hH := w.rates.herm
  have hC := w.rates.one_le
  have hb₀ : 0 < b := by linarith
  have ht := tail_pos κ l n L
  have k₁ := w.inner_local hb₀ (by positivity) (w.short_field hb hc hu hu' hA hB) hD g hg₁ hg₂
  have k₂ (i : J) := w.inner_pair hb (hA i) (hB i) hD g hg₁ hg hK (hm i) (hm' i)
  have he : ∑ x ∈ box n, F x•sym (centered H β (mixed c z (positive (cutoff R R)) A B x)) (around g D x)-∑ i, c i•cubic L F (fun r s => long L R r*g s) (A i) (B i) D-∑ i, c i•contraction F (long L R) (u i) (v i) (A i) (B i) =
      ∑ x ∈ box n, F x•sym (centered H β (mixed c z (shortPart (18*L) (positive (cutoff R R))) A B x)) (around g D x)+
      ∑ i, c i•(∑ x ∈ box n, F x•sym (row (long L R) (A i) (B i) x-gibbs H β (row (long L R) (A i) (B i) x)•1) (around g D x)-cubic L F (fun r s => long L R r*g s) (A i) (B i) D-contraction F (long L R) (u i) (v i) (A i) (B i)) := by
    have e (x : ℤ) := mixed_centered (c:=c) (u:=z) (A:=A) (B:=B) (β:=β) hH (shortPart (18*L) (positive (cutoff R R))) (longPart (18*L) (positive (cutoff R R))) x
    simp only [← parts] at e
    have e' (x : ℤ) (G : Obs d (n+1)) : F x•sym (centered H β (mixed c z (positive (cutoff R R)) A B x)) G = F x•sym (centered H β (mixed c z (shortPart (18*L) (positive (cutoff R R))) A B x)) G+
        ∑ i, c i•(F x•sym (row (long L R) (A i) (B i) x-gibbs H β (row (long L R) (A i) (B i) x)•1) G) := by
      rw [e x,map_add,LinearMap.add_apply,map_sum,LinearMap.sum_apply,smul_add,smul_sum]
      refine congrArg₂ (·+·) rfl (sum_congr rfl fun i _ => ?_)
      rw [map_smul,LinearMap.smul_apply,smul_comm]
      rfl
    rw [sum_congr rfl fun x _ => e' x _,sum_add_distrib,sum_comm]
    simp only [smul_sub,sum_sub_distrib,← smul_sum]
    abel
  rw [he]
  refine (deviation_sum _ _ _ _ hH).trans ((add_le_add k₁ ((dev_sum hH _ _).trans (sum_le_sum fun i _ => ?_))).trans (b:=234000*C*((2+74*Fintype.card J)*b^3)*b*(L^3*√(Φ*R))+∑ _i : J, b*((500*C*b^3+2*K*b)*(L^3*√(Φ*R)+tail κ l n L))) ?_)
  · rw [dev_smul hH]
    exact mul_le_mul (hc i) (k₂ i) (dev_nonneg _ _ _) hb₀.le
  · rw [sum_const,card_univ,nsmul_eq_mul]
    have h₁ : 0 ≤ 234000*C*((2+74*Fintype.card J)*b^3)*b := by positivity
    unfold nearCost
    nlinarith [mul_nonneg h₁ ht.le]

end Window
/-- A sum over pairs of positions at bounded distance. -/
theorem young (F a : ℤ → ℂ) {M : ℕ} (ha₁ : ∀ r, ‖a r‖ ≤ 1) (ha : ∀ r, a r ≠ 0 → |r| ≤ M) : ∑ y ∈ box n, ‖∑ x ∈ box n, F x*a (y-x)‖^2 ≤ (2*M+1)^2*∑ x ∈ box n, ‖F x‖^2 := by
  have h₁ (y : ℤ) : ‖∑ x ∈ box n, F x*a (y-x)‖^2 ≤ (2*M+1)*∑ x ∈ box n, if |y-x| ≤ M then ‖F x‖^2 else 0 := by
    have h₂ : ‖∑ x ∈ box n, F x*a (y-x)‖ ≤ ∑ x ∈ (box n).filter (fun x => |x-y| ≤ M), ‖F x‖ := by
      rw [sum_filter]
      refine norm_sum_le_of_le _ fun x _ => ?_
      rw [abs_sub_comm x y]
      split
      · rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (ha₁ _) (norm_nonneg _)).trans_eq (mul_one _)
      · rename_i h
        have h₀ : a (y-x) = 0 := by_contra fun hc => h (ha _ hc)
        rw [h₀,mul_zero,norm_zero]
    have h₃ : (((box n).filter fun x => |x-y| ≤ M).card:ℝ) ≤ 2*M+1 := by exact_mod_cast window_card n M y
    refine (pow_le_pow_left₀ (norm_nonneg _) h₂ 2).trans ((sq_sum_le_card_mul_sum_sq).trans ?_)
    rw [sum_filter]
    simp only [abs_sub_comm _ y]
    have : 0 ≤ ∑ x ∈ box n, if |y-x| ≤ M then ‖F x‖^2 else 0 := sum_nonneg fun x _ => by split <;> positivity
    simp only [abs_sub_comm _ y] at h₃
    exact mul_le_mul_of_nonneg_right h₃ this
  refine (sum_le_sum fun y _ => h₁ y).trans ?_
  have h₂ : ∑ y ∈ box n, ∑ x ∈ box n, (if |y-x| ≤ M then ‖F x‖^2 else 0) ≤ (2*(M:ℝ)+1)*∑ x ∈ box n, ‖F x‖^2 := by
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast window_card n M x) (sq_nonneg _)
  rw [← mul_sum,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

theorem long_bound (L R : ℕ) (r : ℤ) (h : long L R r ≠ 0) : |r| ≤ (2*R:ℕ) := by
  have := (Window.cutoff_parts R L).2.1 r h
  rw [abs_of_nonneg (by omega)]
  push_cast
  exact this.2

/-- The sum of the coefficients of the long pairs. -/
def mass (L R : ℕ) : ℂ := ∑ r ∈ Icc (1:ℤ) (2*R), long L R r

theorem mass_norm (L R : ℕ) : ‖mass L R‖ ≤ 2*R := by
  refine (norm_sum_le_of_le (n:=fun _ => (1:ℝ)) _ fun r _ => (Window.cutoff_parts R L).2.2 r).trans_eq ?_
  rw [sum_const,Int.card_Icc,nsmul_eq_mul,mul_one,show (2*(R:ℤ)+1-1).toNat = 2*R by omega]
  push_cast
  rfl

theorem mass_sum (L R : ℕ) {x : ℤ} (hx : -1 ≤ x+1) (hx' : x+2*R ≤ n+1) : ∑ y ∈ box n, long L R (y-x) = mass L R := by
  rw [mass]
  refine sum_bij_ne_zero (fun y _ _ => y-x) (fun y _ hy => ?_) (fun a _ _ b _ _ h => by omega) (fun r hr hne => ⟨x+r,?_,?_,by ring⟩) (fun _ _ _ => rfl)
  · have h := (Window.cutoff_parts R L).2.1 _ hy
    have h₀ : 1 ≤ y-x := by
      by_contra hc
      refine hy ?_
      change longPart (18*L) (positive (cutoff R R)) (y-x) = 0
      unfold longPart
      split
      · exact ite_eq_right hc
      · rfl
    exact mem_Icc.mpr ⟨h₀,h.2⟩
  · have := mem_Icc.mp hr
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · rwa [add_sub_cancel_left]

namespace Window
variable (w : Window H β C κ l L R F Φ Δ)
include w

/-- The size of the contractions. -/
theorem contraction_size (hb : 0 < b) {A B : ℤ → Obs d (n+1)} (hA : Field H β l b A) (hB : Field H β l b B) {u v : ℂ} (hu : ‖u‖ ≤ K) (hv : ‖v‖ ≤ K) :
    deviation H β (contraction F (long L R) u v A B) ≤ 40*C*(l+1)*b*K*(R*√Φ) := by
  have hC := w.rates.one_le
  have hK : 0 ≤ K := (norm_nonneg _).trans hu
  have hR : (1:ℝ) ≤ R := by exact_mod_cast w.R_pos
  have hH := w.rates.herm
  have ha₁ := (Window.cutoff_parts R L).2.2
  have e : contraction F (long L R) u v A B = u•∑ y ∈ box n, (∑ x ∈ box n, F x*long L R (y-x))•B y+v•∑ x ∈ box n, (F x*∑ y ∈ box n, long L R (y-x))•A x := by
    unfold contraction
    simp only [smul_add,sum_add_distrib]
    congr 1
    · rw [sum_comm,smul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_smul,smul_sum]
      exact sum_congr rfl fun x _ => smul_comm _ _ _
    · rw [smul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum,sum_smul,smul_sum]
      exact sum_congr rfl fun y _ => smul_comm _ _ _
  have h₀ : 2*((2*R:ℕ):ℝ)+1 ≤ 5*R := by push_cast; linarith
  have root {t : ℝ} (ht : t ≤ (2*((2*R:ℕ):ℝ)+1)^2*∑ x ∈ box n, ‖F x‖^2) : √t ≤ 5*R*√Φ := by
    refine (Real.sqrt_le_sqrt ht).trans ?_
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
    exact mul_le_mul h₀ (Real.sqrt_le_sqrt w.total) (Real.sqrt_nonneg _) (by positivity)
  have k₁ := (w.rates.locals hB.near hb hB.norm (box n) fun y => ∑ x ∈ box n, F x*long L R (y-x)).trans (mul_le_mul_of_nonneg_left (root (young F (long L R) ha₁ (long_bound L R))) (by positivity))
  have k₂ := (w.rates.locals hA.near hb hA.norm (box n) fun x => F x*∑ y ∈ box n, long L R (y-x)).trans (mul_le_mul_of_nonneg_left (root (by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [norm_mul,mul_pow,mul_comm]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
    exact (Real.le_norm_self _).trans (by simpa using window_sum (n:=n) (q:=2*R) (fun y => long L R (y-x)) x (fun y => ha₁ _) fun y hy => long_bound L R _ hy))) (by positivity))
  rw [e]
  refine (deviation_sum _ _ _ _ hH).trans ?_
  rw [dev_smul hH,dev_smul hH]
  refine (add_le_add (mul_le_mul hu k₁ (dev_nonneg _ _ _) hK) (mul_le_mul hv k₂ (dev_nonneg _ _ _) hK)).trans_eq ?_
  ring

end Window

section
variable {ι : Type} [Fintype ι] {m : ℕ} {c : ι × ι → ℂ} {D j : ι → ℤ → Obs d (n+1)} {u : ℤ → Obs d (n+1)} {s : ι → ι → ℂ}

/-- A constant for the size of the primitive. -/
def primCost (C b K : ℝ) (l N : ℕ) : ℝ := nearCost C b K N+N*(b*(14*C*(l+1)^3*b^3))+N*(b*(40*C*(l+1)*b*K))

/-- The products of three separated operators with the gradient of the weights. -/
def edges₃ (L R : ℕ) (F : ℤ → ℂ) (D j : ι → ℤ → Obs d (n+1)) (c : ι × ι → ℂ) (e : ι) : Obs d (n+1) :=
  ∑ p, c p•cubic L (fun x => F x-F (x-1)) (fun r s => long L R r*cutoff R (3*R) (s+1)) (fun x => j p.1 (x-1)) (D p.2) (D e)

namespace Window

/-- **The size of the primitive.** -/
theorem primitive_sharp (w : Window H β C κ l L R F Φ Δ) (hP : Pairing H₀ H β l b D j c z u m) (hB : Balance H β κ l L R D j s K) (hb : 1 ≤ b) (hK : 0 ≤ K) (e : ι) :
    deviation H β (primitive H β R F D c z e) ≤ primCost C b K l (Fintype.card (ι × ι))*(R*√Φ+L^3*√(Φ*R)+tail κ l n L) := by
  have hH := w.rates.herm
  have hC := w.rates.one_le
  have hb₀ : 0 < b := by linarith
  have hR : (1:ℝ) ≤ R := by exact_mod_cast w.R_pos
  have ht := tail_pos κ l n L
  have hg₂ (r : ℤ) (h : cutoff R (3*R) r ≠ 0) : |r| ≤ (4*R:ℕ) := by
    by_contra hc
    exact h (cutoff_zero (by push_cast at hc ⊢; omega))
  have k := w.nearby hb hP.coefficient (fun x => (hP.correction x).1) (fun x => (hP.correction x).2) (fun p => hP.spin p.1) (fun p => hP.spin p.2) (hP.spin e) (cutoff R (3*R)) (cutoff_norm R _)
    (fun s hs => cutoff_one w.R_pos (by push_cast; omega)) (fun r h => by have := hg₂ r h; push_cast at this; omega) hK (u:=fun p => s p.1 e) (v:=fun p => s p.2 e) (fun p => hB.static p.1 e) fun p => hB.static p.2 e
  have k₁ (p : ι × ι) : deviation H β (cubic L F (fun r s => long L R r*cutoff R (3*R) s) (D p.1) (D p.2) (D e)) ≤ 14*C*(l+1)^3*b^3*(R*√Φ) := by
    refine (w.cubic_size (hP.spin p.1) (hP.spin p.2) (hP.spin e) hb₀ _ (fun r s h => ?_) (α:=45*R^2) (fun x => ?_) (by positivity)).trans ?_
    · have := (Window.cutoff_parts R L).2.1 r (left_ne_zero_of_mul h)
      rw [abs_of_nonneg (by omega)]
      omega
    · have h₁ (r : ℤ) : ∑ z ∈ box n, ‖long L R r*cutoff R (3*R) (z-x)‖^2 ≤ (2*(4*R:ℕ)+1)*‖long L R r‖^2 := by
        refine square_sum (n:=n) (fun s => long L R r*cutoff R (3*R) s) (c:=‖long L R r‖) (M:=4*R) (fun s => ?_) (fun s hs => hg₂ s (right_ne_zero_of_mul hs)) x
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (cutoff_norm R _ s) (norm_nonneg _)).trans_eq (mul_one _)
      refine (sum_le_sum fun y _ => h₁ (y-x)).trans ?_
      rw [← mul_sum]
      have h₂ := square_sum (n:=n) (long L R) (c:=1) (M:=2*R) (Window.cutoff_parts R L).2.2 (long_bound L R) x
      refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_
      push_cast
      nlinarith
    · have h₁ : √(Φ*(45*(R:ℝ)^2)) ≤ 7*(R*√Φ) := by
        rw [Real.sqrt_le_left (by positivity),mul_pow,mul_pow,Real.sq_sqrt w.sum_nonneg']
        have := mul_nonneg w.sum_nonneg' (sq_nonneg (R:ℝ))
        linarith
      calc _ ≤ 2*C*(l+1)^3*b^3*(7*(R*√Φ)) := mul_le_mul_of_nonneg_left h₁ (by positivity)
        _ = _ := by ring
  have k₂ (p : ι × ι) := w.contraction_size hb₀ (hP.spin p.1) (hP.spin p.2) (hB.bounded p.1 e) (hB.bounded p.2 e)
  have total (Z : ι × ι → Obs d (n+1)) {t : ℝ} (hZ : ∀ p, deviation H β (Z p) ≤ t) : deviation H β (∑ p, c p•Z p) ≤ Fintype.card (ι × ι)*(b*t) := by
    refine (dev_sum hH _ _).trans ((sum_le_sum (g:=fun _ => b*t) fun p _ => ?_).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul]))
    rw [dev_smul hH]
    exact mul_le_mul (hP.coefficient p) (hZ p) (dev_nonneg _ _ _) hb₀.le
  change deviation H β (primitive H β R F D c z e-_-_) ≤ _ at k
  have h₁ := total _ k₁
  have h₂ := total _ k₂
  generalize ∑ p, c p•cubic L F (fun r s => long L R r*cutoff R (3*R) s) (D p.1) (D p.2) (D e) = X at k h₁
  generalize ∑ p, c p•contraction F (long L R) (s p.1 e) (s p.2 e) (D p.1) (D p.2) = Y at k h₂
  rw [show primitive H β R F D c z e = primitive H β R F D c z e-X-Y+X+Y by abel]
  refine (deviation_sum _ _ _ _ hH).trans ((add_le_add ((deviation_sum _ _ _ _ hH).trans (add_le_add k h₁)) h₂).trans ?_)
  have n₀ : 0 ≤ nearCost C b K (Fintype.card (ι × ι)) := by unfold nearCost; positivity
  have n₁ : 0 ≤ Fintype.card (ι × ι)*(b*(14*C*(l+1)^3*b^3)) := by positivity
  have n₂ : 0 ≤ Fintype.card (ι × ι)*(b*(40*C*(l+1)*b*K)) := by positivity
  have n₃ : 0 ≤ R*√Φ := by positivity
  have n₄ : 0 ≤ L^3*√(Φ*R) := by positivity
  have n₅ : 0 ≤ L^3*√(Φ*R)+tail κ l n L := by positivity
  unfold primCost
  linarith [mul_nonneg n₀ n₃,mul_nonneg n₁ n₅,mul_nonneg n₂ n₅]

/-- **The leading form of the term with the gradient of the weights.** -/
theorem gradient_form (w : Window H β C κ l L R (fun x => F x-F (x-1)) Φ Δ) (hP : Pairing H₀ H β l b D j c z u m) (hB : Balance H β κ l L R D j s K) (hb : 1 ≤ b) (hK : 0 ≤ K) (e : ι) :
    deviation H β (gradient H β R F D j c u e-edges₃ L R F D j c e-∑ p, (c p*(s p.2 e*mass L R))•∑ x ∈ box n, (F x-F (x-1))•j p.1 (x-1)) ≤ nearCost C b K (Fintype.card (ι × ι))*(L^3*√(Φ*R)+tail κ l n L) := by
  have hg₂ (r : ℤ) (h : cutoff R (3*R) (r+1) ≠ 0) : |r| ≤ 4*R+1 := by
    by_contra hc
    refine h (cutoff_zero ?_)
    have := abs_sub_abs_le_abs_sub r (-1)
    rw [abs_neg,abs_one,sub_neg_eq_add] at this
    push_cast
    omega
  have k := w.nearby hb hP.coefficient (fun x => (hP.contact x).1) (fun x => (hP.contact x).2) (fun p => hP.shifted p.1) (fun p => hP.spin p.2) (hP.spin e) (fun s => cutoff R (3*R) (s+1)) (fun s => cutoff_norm R _ _)
    (fun s hs => cutoff_one w.R_pos (by have := abs_add_le s 1; rw [abs_one] at this; push_cast; omega)) hg₂ hK (u:=fun _ => 0) (v:=fun p => s p.2 e) (fun p => hB.shifted p.1 e) fun p => hB.static p.2 e
  have e₁ (x : ℤ) : around (fun s => cutoff R (3*R) (s+1)) (D e) x = around (cutoff R (3*R)) (D e) (x-1) := by
    unfold around
    refine sum_congr rfl fun z _ => ?_
    change cutoff R (3*R) (z-x+1)•_ = _
    rw [show z-x+1 = z-(x-1) by ring]
  have e₂ (p : ι × ι) : contraction (fun x => F x-F (x-1)) (long L R) 0 (s p.2 e) (fun x => j p.1 (x-1)) (D p.2) = (s p.2 e*mass L R)•∑ x ∈ box n, (F x-F (x-1))•j p.1 (x-1) := by
    unfold contraction
    rw [smul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [zero_smul,zero_add]
    rw [← sum_smul,← mul_sum]
    by_cases hx : F x-F (x-1) = 0
    · simp [hx]
    · have := w.room x hx
      rw [mass_sum L R (by omega) (by omega),smul_smul,smul_smul]
      congr 1
      ring
  simp only [e₁,e₂] at k
  unfold gradient edges₃
  simp only [mul_smul] at k ⊢
  exact k

end Window
end
end Kpz.ThermalOrder
