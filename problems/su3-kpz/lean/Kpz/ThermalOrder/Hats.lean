import Kpz.ThermalOrder.Fills
import Kpz.ThermalOrder.Exchange

/-!
# Blocks of a current and hat functions of a charge

Two kinds of localized operators have approximate primitives at a sequence of scales, namely the total current on a block and the sum of a charge with a hat function as weight. The time derivative of the second one
is the difference of two block currents divided by the width of the hat.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.ThermalState Kpz.ThermalTransport
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ} [NeZero d] {H₀ H : Obs d (n+1)} {β C κ Λ N b : ℝ} {j D : ℤ → Obs d (n+1)} {ε : ℕ → ℝ} {l m P ρ : ℕ} {lo hi : ℤ}

/-- Approximate primitives of the current on blocks of `ρ/m^q` sites for the levels `q = 1, …, P`. -/
structure Levels (H₀ H : Obs d (n+1)) (β C κ : ℝ) (j : ℤ → Obs d (n+1)) (Λ : ℝ) (ε : ℕ → ℝ) (N : ℝ) (m P ρ : ℕ) (lo hi : ℤ) : Prop where
  factor : 2 ≤ m
  many : 1 ≤ P
  divides : m^P ∣ ρ
  width : 0 < ρ
  filled : ∀ q, 1 ≤ q → q ≤ P → Filled H₀ H β j (Λ*(ρ/m^q:ℕ)*√(ρ/m^q:ℕ)) (ε q*√(ρ/m^q:ℕ)) N (ρ/m^q) lo hi
  small : ∀ q, 1 ≤ q → q ≤ P → (2*m^q+8)*(C*Real.exp (-(κ*(ρ/m^q:ℕ)))*N^2) ≤ (ε q*√(ρ/m^q:ℕ))^2
  nonneg : ∀ q, 0 ≤ ε q
  le : ∀ q, 1 ≤ q → q ≤ P → ε q ≤ Λ*(ρ/m^q:ℕ)
  one_le : 1 ≤ Λ
  start : ε 0 = ε 1
  norm : 0 ≤ N

/-- The sizes of the primitives relative to the width. -/
def lam (Λ : ℝ) (m : ℕ) (q : ℕ) : ℝ := if q = 0 then 1 else Λ/m^q

theorem Levels.split (h : Levels H₀ H β C κ j Λ ε N m P ρ lo hi) {q : ℕ} (hq : q ≤ P) : m^q*(ρ/m^q) = ρ ∧ 0 < ρ/m^q ∧ ρ/m^q ≤ ρ := by
  have h₁ : m^q ∣ ρ := (pow_dvd_pow m hq).trans h.divides
  have h₂ : m^q*(ρ/m^q) = ρ := Nat.mul_div_cancel' h₁
  refine ⟨h₂,Nat.pos_of_ne_zero fun h₀ => ?_,Nat.div_le_self _ _⟩
  rw [h₀,mul_zero] at h₂
  have := h.width
  omega

/-- A sum over `K` groups of blocks with bounded coefficients, at the level `q`. -/
theorem Levels.sum (hR : Rates H β C κ) (h : Levels H₀ H β C κ j Λ ε N m P ρ lo hi) {q : ℕ} (h₁ : 1 ≤ q) (hq : q ≤ P) {K : ℕ} (hK : K ≤ 2) (c : ℕ → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) (x₀ : ℤ) (hx : lo ≤ x₀) (hx' : x₀+K*ρ ≤ hi) :
    ∃ W E : Obs d (n+1), dot H₀ W = ∑ i ∈ range K, c i•∑ y ∈ Ico (x₀+i*ρ) (x₀+i*ρ+ρ), j y+E ∧ (gibbs H β W = 0 ∧ gibbs H β E = 0) ∧
      (deviation H β W ≤ 3*√(2*ρ)*(Λ*(ρ/m^q)) ∧ deviation H β E ≤ 3*√(2*ρ)*ε q) ∧ (Avoid (fun i => (x₀:ℝ)+K*ρ+ρ < (i.val:ℝ)) W ∧ Avoid (fun i => (x₀:ℝ)+K*ρ+ρ < (i.val:ℝ)) E) ∧
      (Avoid (fun i => (i.val:ℝ) < x₀-ρ) W ∧ Avoid (fun i => (i.val:ℝ) < x₀-ρ) E) ∧ ‖W‖ ≤ 2*m^P*N ∧ ‖E‖ ≤ 2*m^P*N := by
  obtain ⟨s₁,s₂,s₃⟩ := h.split hq
  generalize hη : ρ/m^q = η at s₁ s₂ s₃
  have hm : 0 < m := by have := h.factor; omega
  have hmq : 0 < m^q := Nat.pow_pos hm
  have hF := h.filled q h₁ hq
  have hS := h.small q h₁ hq
  have hle := h.le q h₁ hq
  rw [hη] at hF hS hle
  have hK' : (K:ℝ) ≤ 2 := by exact_mod_cast hK
  have hmq' : (0:ℝ) < (m:ℝ)^q := by exact_mod_cast hmq
  have hρ : ((m:ℝ)^q)*η = ρ := by exact_mod_cast s₁
  have hη₀ : (0:ℝ) < η := by exact_mod_cast s₂
  have hη₁ : (η:ℝ) ≤ ρ := by exact_mod_cast s₃
  have hΛ := h.one_le
  have hε := h.nonneg q
  have hexp : 0 ≤ C*Real.exp (-(κ*η))*N^2 := by have := hR.one_le; positivity
  obtain ⟨W,E,k₁,k₂,k₃,k₄,k₅,k₆⟩ := hF.sum hR s₂ (K*m^q) (fun i => c (i/m^q)) (fun i _ => hc _) x₀ hx (by
      have : ((K*m^q:ℕ):ℤ)*η = K*ρ := by rw [← s₁]; push_cast; ring
      rw [this]; exact hx') (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)) (by positivity) (by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hexp) hS
      push_cast
      have := mul_le_mul_of_nonneg_right hK' hmq'.le
      linarith)
  have eK : (((K*m^q:ℕ)):ℝ)*η = K*ρ := by rw [← hρ]; push_cast; ring
  rw [eK] at k₄
  have hsum : ∑ i ∈ range (K*m^q), c (i/m^q)•∑ y ∈ Ico (x₀+i*η) (x₀+i*η+η), j y = ∑ i ∈ range K, c i•∑ y ∈ Ico (x₀+i*ρ) (x₀+i*ρ+ρ), j y := by
    clear hx' hK hK' k₁ k₂ k₃ k₄ k₅ k₆ eK
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
      congr 1
      have e₁ : ∑ i ∈ range (m^q), ∑ y ∈ Ico (x₀+K*ρ+i*η) (x₀+K*ρ+i*η+η), j y = ∑ y ∈ Ico (x₀+K*ρ) (x₀+K*ρ+ρ), j y := by
        rw [← sum_blocks]
        have : (((m^q:ℕ)):ℤ)*η = ρ := by exact_mod_cast s₁
        rw [this]
      rw [← e₁,smul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      have e₂ : (K*m^q+i)/m^q = K := by
        rw [mul_comm,Nat.mul_add_div hmq,Nat.div_eq_of_lt hi',add_zero]
      have e₃ : x₀+((K*m^q+i:ℕ):ℤ)*η = x₀+K*ρ+i*η := by rw [← s₁]; push_cast; ring
      rw [e₂,e₃]
  rw [hsum] at k₁
  have hsq : √((K*m^q:ℕ):ℝ)*√(η:ℝ) ≤ √(2*ρ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _),eK]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hK' (Nat.cast_nonneg _))
  have hr₁ : (x₀:ℝ)+K*ρ+η ≤ x₀+K*ρ+ρ := by linarith
  have hpow : (((K*m^q:ℕ)):ℝ)*N ≤ 2*m^P*N := by
    refine mul_le_mul_of_nonneg_right ?_ h.norm
    push_cast
    have : ((m:ℝ)^q) ≤ (m:ℝ)^P := pow_le_pow_right₀ (by exact_mod_cast hm) hq
    exact mul_le_mul hK' this hmq'.le (by norm_num)
  have hη₂ : (η:ℝ) = ρ/m^q := by rw [eq_div_iff hmq'.ne',mul_comm]; exact hρ
  refine ⟨W,E,k₁,k₂,⟨k₃.1.trans ?_,k₃.2.trans ?_⟩,⟨k₄.1.mono fun i hi => hr₁.trans_lt hi,k₄.2.mono fun i hi => hr₁.trans_lt hi⟩,⟨k₅.1.mono fun i hi => by linarith,k₅.2.mono fun i hi => by linarith⟩,k₆.1.trans hpow,k₆.2.trans hpow⟩
  · rw [← hη₂]
    calc _ = 3*(√((K*m^q:ℕ):ℝ)*√(η:ℝ))*(Λ*η) := by ring
      _ ≤ _ := by gcongr
  · calc _ = 3*(√((K*m^q:ℕ):ℝ)*√(η:ℝ))*ε q := by ring
      _ ≤ _ := by gcongr

/-- A constant for the sizes of the sources. -/
def slotCost (C b : ℝ) (l : ℕ) : ℝ := 8*C*(l+1)*b

/-- A bound for all operator norms at one place. -/
def slotNorm (N b : ℝ) (m P ρ : ℕ) : ℝ := 2*(m^P*N+ρ*b)

theorem block_near {A : ℤ → Obs d (n+1)} (hA : ∀ x : ℤ, Near l x (A x)) (hl : l ≤ ρ) {x y : ℤ} (h₁ : x-ρ ≤ y) (h₂ : y ≤ x+ρ) : Near (2*ρ) x (A y) := (hA y).move (by
  have : |(y:ℝ)-x| ≤ ρ := abs_le.mpr ⟨by have : (x:ℝ)-ρ ≤ y := by exact_mod_cast h₁
                                         linarith,by have : (y:ℝ) ≤ x+ρ := by exact_mod_cast h₂
                                                     linarith⟩
  have : (l:ℝ) ≤ ρ := by exact_mod_cast hl
  linarith)

theorem field_size (hR : Rates H β C κ) (hb : 0 < b) (hj : Field H β l b j) (s : Finset ℤ) (a : ℤ → ℂ) (ha : ∀ y ∈ s, ‖a y‖ ≤ 1) {T : ℝ} (hs : (s.card:ℝ) ≤ T) : deviation H β (∑ y ∈ s, a y•j y) ≤ 4*C*(l+1)*b*√T := by
  have hC := hR.one_le
  refine (hR.locals hj.near hb hj.norm s a).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_trans ?_ hs)) (by positivity))
  refine (sum_le_sum fun y hy => pow_le_one₀ (norm_nonneg _) (ha y hy) (n:=2)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,mul_one]

theorem sqrt_two_mul {x : ℝ} (hx : 0 ≤ x) : √(2*x) ≤ 3/2*√x := by
  rw [Real.sqrt_mul (by norm_num)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

theorem Levels.lam_le (h : Levels H₀ H β C κ j Λ ε N m P ρ lo hi) (hm : Λ ≤ m) : lam Λ m 1 ≤ 1 := by
  have : (0:ℝ) < m := by exact_mod_cast (by have := h.factor; omega : 0 < m)
  rw [lam,ite_eq_right one_ne_zero,pow_one]
  exact div_le_one_of_le₀ hm this.le

/-- The total current on a block, with its approximate primitives. -/
theorem Levels.block (hR : Rates H β C κ) (h : Levels H₀ H β C κ j Λ ε N m P ρ lo hi) (hm : Λ ≤ m) (hb : 1 ≤ b) (hj : Field H β l b j) (hl : l ≤ ρ) (x : ℤ) (hx : lo ≤ x) (hx' : x+ρ ≤ hi) :
    ∃ V E : ℕ → Obs d (n+1), Slot H₀ H β (2*ρ) x (slotCost C b l*√ρ) ρ (lam Λ m) ε (slotNorm N b m P ρ) P (∑ y ∈ Ico x (x+ρ), j y) V E := by
  have hC := hR.one_le
  have hN := h.norm
  have hρ : (0:ℝ) < ρ := by exact_mod_cast h.width
  have hl₀ : (0:ℝ) ≤ l := Nat.cast_nonneg l
  have hm₀ : (1:ℝ) ≤ m := by exact_mod_cast (by have := h.factor; omega : 1 ≤ m)
  have hc : 8 ≤ slotCost C b l := by
    have a₁ : 1 ≤ C*(l+1) := one_le_mul_of_one_le_of_one_le hC (by linarith)
    have a₂ := one_le_mul_of_one_le_of_one_le a₁ hb
    unfold slotCost
    linarith
  have hex (q : ℕ) (h₁ : 1 ≤ q) (hq : q ≤ P) := h.sum hR h₁ hq (K:=1) (by norm_num) (fun _ => 1) (fun _ => norm_one.le) x hx (by push_cast; linarith)
  have hex' (q : ℕ) : ∃ W E : Obs d (n+1), q ≤ P → dot H₀ W = ∑ y ∈ Ico x (x+ρ), j y+E ∧ (gibbs H β W = 0 ∧ gibbs H β E = 0) ∧ (deviation H β W ≤ slotCost C b l*√ρ*(ρ*lam Λ m q) ∧ deviation H β E ≤ slotCost C b l*√ρ*ε q) ∧
      (Near (2*ρ) x W ∧ Near (2*ρ) x E) ∧ ‖W‖ ≤ 2*m^P*N ∧ ‖E‖ ≤ 2*m^P*N := by
    by_cases hq : q ≤ P
    · obtain ⟨W,E,k₁,k₂,k₃,k₄,k₅,k₆⟩ := hex (max q 1) (le_max_right _ _) (max_le hq h.many)
      refine ⟨W,E,fun _ => ⟨by simpa using k₁,k₂,⟨k₃.1.trans ?_,k₃.2.trans ?_⟩,⟨fun i hi => ?_,fun i hi => ?_⟩,k₆⟩⟩
      · have hle : Λ*(ρ/m^(max q 1)) ≤ ρ*lam Λ m q := by
          rcases Nat.eq_zero_or_pos q with rfl | h₀
          · have := h.lam_le hm
            rw [lam,ite_eq_right one_ne_zero] at this
            rw [lam,ite_eq_left rfl,max_eq_right (by norm_num)]
            calc _ = ρ*(Λ/m^1) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left this hρ.le
          · rw [lam,ite_eq_right (by omega),max_eq_left h₀]
            exact le_of_eq (by ring)
        have h₀ : 0 ≤ Λ*(ρ/(m:ℝ)^(max q 1)) := by have := h.one_le; positivity
        calc _ ≤ 3*(3/2*√ρ)*(ρ*lam Λ m q) := mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_two_mul hρ.le) (by norm_num)) hle h₀ (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [Real.sqrt_nonneg (ρ:ℝ)]) (h₀.trans hle)
      · have hε : ε (max q 1) = ε q := by
          rcases Nat.eq_zero_or_pos q with rfl | h₀
          · exact h.start.symm
          · rw [max_eq_left h₀]
        rw [hε]
        refine mul_le_mul_of_nonneg_right ?_ (h.nonneg q)
        calc _ ≤ 3*(3/2*√(ρ:ℝ)) := mul_le_mul_of_nonneg_left (sqrt_two_mul hρ.le) (by norm_num)
          _ ≤ _ := by nlinarith [Real.sqrt_nonneg (ρ:ℝ)]
      all_goals
        have hi' : 2*(ρ:ℝ) < |(i.val:ℝ)-x| := hi
        rcases lt_abs.mp hi' with hi' | hi'
      · exact k₄.1 i (by push_cast; linarith)
      · exact k₅.1 i (by linarith)
      · exact k₄.2 i (by push_cast; linarith)
      · exact k₅.2 i (by linarith)
    · exact ⟨0,0,fun hc => (hq hc).elim⟩
  choose V E hV using hex'
  have hle : 2*(m:ℝ)^P*N ≤ slotNorm N b m P ρ := by
    unfold slotNorm
    have : 0 ≤ (ρ:ℝ)*b := by positivity
    linarith
  refine ⟨V,E,⟨fun q hq => (hV q hq).1,⟨Near.sum _ _ fun y hy => ?_,fun q hq => (hV q hq).2.2.2.1⟩,⟨?_,fun q hq => (hV q hq).2.1⟩,⟨?_,fun q hq => (hV q hq).2.2.1⟩,⟨?_,fun q hq => ⟨(hV q hq).2.2.2.2.1.trans hle,(hV q hq).2.2.2.2.2.trans hle⟩⟩⟩⟩
  · have := mem_Ico.mp hy
    exact block_near hj.near hl (by omega) (by omega)
  · rw [gibbs_sum]
    exact sum_eq_zero fun y _ => hj.mean y
  · have k := field_size hR (by linarith) hj (Ico x (x+ρ)) (fun _ => 1) (fun _ _ => norm_one.le) (T:=ρ) (by rw [Int.card_Ico]; simp)
    simp only [one_smul] at k
    refine k.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    unfold slotCost
    have : 0 ≤ C*(l+1)*b := by positivity
    linarith
  · refine (norm_sum_le_of_le _ fun y _ => hj.norm y).trans ?_
    rw [sum_const,Int.card_Ico,nsmul_eq_mul]
    unfold slotNorm
    have : 0 ≤ (m:ℝ)^P*N := by positivity
    have : 0 ≤ (ρ:ℝ)*b := by positivity
    simp
    linarith

/-- A charge weighted with a hat function of width `ρ`. -/
def hat (D : ℤ → Obs d (n+1)) (ρ : ℕ) (x : ℤ) : Obs d (n+1) := ∑ y ∈ Ico (x-ρ) (x+ρ), cutoff ρ 0 (y-x)•D y

theorem hat_value {r : ℤ} (h : |r| ≤ ρ) (hρ : 0 < ρ) : cutoff ρ 0 r = 1-|r|/ρ := by
  have hρ' : (0:ℝ) < ρ := by exact_mod_cast hρ
  have h' : |(r:ℝ)| ≤ ρ := by exact_mod_cast h
  rw [cutoff,level]
  have e : (((0:ℕ):ℝ)+ρ-|(r:ℝ)|)/ρ = 1-|(r:ℝ)|/ρ := by
    push_cast
    field_simp
    ring
  have h₁ : |(r:ℝ)|/ρ ≤ 1 := div_le_one_of_le₀ h' hρ'.le
  have h₂ : 0 ≤ |(r:ℝ)|/ρ := by positivity
  rw [e,min_eq_right (by linarith),max_eq_right (by linarith),← Int.cast_abs]
  simp only [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_natCast]

omit [NeZero d] in
theorem shift_ico {M : Type*} [AddCommMonoid M] (f : ℤ → M) (a b : ℤ) : ∑ y ∈ Ico a b, f (y-1) = ∑ y ∈ Ico (a-1) (b-1), f y :=
  sum_nbij' (fun y => y-1) (fun y => y+1) (fun y hy => by have := mem_Ico.mp hy; exact mem_Ico.mpr ⟨by omega,by omega⟩) (fun y hy => by have := mem_Ico.mp hy; exact mem_Ico.mpr ⟨by omega,by omega⟩) (fun y _ => by ring)
    (fun y _ => by ring) fun _ _ => rfl

/-- The time derivative of a hat function is the difference of the currents on its two halves. -/
theorem hat_dot (hD : ∀ x, dot H (D x) = j (x-1)-j x) (hρ : 0 < ρ) (x : ℤ) : dot H (hat D ρ x) = ((ρ:ℂ)⁻¹)•(∑ y ∈ Ico (x-ρ) x, j y-∑ y ∈ Ico x (x+ρ), j y) := by
  have hρ' : (ρ:ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have e₁ : dot H (hat D ρ x) = ∑ y ∈ Ico (x-ρ) (x+ρ), cutoff ρ 0 (y-x)•j (y-1)-∑ y ∈ Ico (x-ρ) (x+ρ), cutoff ρ 0 (y-x)•j y := by
    rw [hat,map_sum,← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by rw [map_smul,hD,smul_sub]
  have e₂ : ∑ y ∈ Ico (x-ρ) (x+ρ), cutoff ρ 0 (y-x)•j (y-1) = ∑ y ∈ Ico (x-ρ) (x+ρ), cutoff ρ 0 (y+1-x)•j y := by
    have k := shift_ico (fun y => cutoff ρ 0 (y+1-x)•j y) (x-ρ) (x+ρ)
    simp only [sub_add_cancel] at k
    rw [k]
    have z₁ : cutoff ρ 0 (x-ρ-1+1-x) = 0 := cutoff_zero (by push_cast; rw [show x-ρ-1+1-x = -(ρ:ℤ) by ring,abs_neg,Nat.abs_cast]; omega)
    have z₂ : cutoff ρ 0 (x+ρ-1+1-x) = 0 := cutoff_zero (by push_cast; rw [show x+ρ-1+1-x = (ρ:ℤ) by ring,Nat.abs_cast]; omega)
    have a₁ : Ico (x-ρ-1) (x+ρ-1) = insert (x-ρ-1) (Ico (x-ρ) (x+ρ-1)) := by ext y; simp only [mem_insert,mem_Ico]; omega
    have a₂ : Ico (x-ρ) (x+ρ) = insert (x+ρ-1) (Ico (x-ρ) (x+ρ-1)) := by ext y; simp only [mem_insert,mem_Ico]; omega
    rw [a₁,a₂,sum_insert (by simp),sum_insert (by simp),z₁,z₂,zero_smul,zero_smul]
  rw [e₁,e₂,← sum_sub_distrib,smul_sub,smul_sum,smul_sum]
  have a₃ : Ico (x-ρ) (x+ρ) = Ico (x-ρ) x ∪ Ico x (x+ρ) := (Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
  rw [a₃,sum_union (Ico_disjoint_Ico_consecutive _ _ _)]
  refine (congrArg₂ (·+·) ?_ ?_).trans (sub_eq_add_neg _ _).symm
  · refine sum_congr rfl fun y hy => ?_
    have := mem_Ico.mp hy
    rw [← sub_smul,hat_value (abs_le.mpr ⟨by omega,by omega⟩) hρ,hat_value (abs_le.mpr ⟨by omega,by omega⟩) hρ,abs_of_nonpos (by omega),abs_of_nonpos (by omega)]
    congr 1
    push_cast
    field_simp
    ring
  · rw [← sum_neg_distrib]
    refine sum_congr rfl fun y hy => ?_
    have := mem_Ico.mp hy
    rw [← sub_smul,hat_value (abs_le.mpr ⟨by omega,by omega⟩) hρ,hat_value (abs_le.mpr ⟨by omega,by omega⟩) hρ,abs_of_nonneg (by omega),abs_of_nonneg (by omega),← neg_smul]
    congr 1
    push_cast
    field_simp
    ring

theorem slotCost_large (hC : 1 ≤ C) (hb : 1 ≤ b) : 8 ≤ slotCost C b l ∧ 8*(C*(l+1)*b) = slotCost C b l := by
  have a₁ : 1 ≤ C*(l+1) := one_le_mul_of_one_le_of_one_le hC (by linarith [show (0:ℝ) ≤ l from Nat.cast_nonneg l])
  have a₂ := one_le_mul_of_one_le_of_one_le a₁ hb
  unfold slotCost
  constructor <;> linarith

/-- A charge weighted with a hat function, with its approximate primitives. The source is a difference of two block currents. -/
theorem Levels.hat (hR : Rates H β C κ) (h : Levels H₀ H β C κ j Λ ε N m P ρ lo hi) (hm : Λ ≤ m) (hb : 1 ≤ b) (hj : Field H β l b j) (hD : Field H β l b D) (hd : ∀ x, dot H₀ (D x) = j (x-1)-j x) (hl : l ≤ ρ) (x : ℤ)
    (hx : lo ≤ x-ρ) (hx' : x+ρ ≤ hi) : ∃ (S : Obs d (n+1)) (V E : ℕ → Obs d (n+1)), Slot H₀ H β (2*ρ) x (slotCost C b l*√ρ/ρ) ρ (lam Λ m) ε (slotNorm N b m P ρ) P S V E ∧ V 0 = hat D ρ x := by
  have hC := hR.one_le
  have hH := hR.herm
  have hN := h.norm
  have hρ : (0:ℝ) < ρ := by exact_mod_cast h.width
  have hρ₁ : (1:ℝ) ≤ ρ := by exact_mod_cast h.width
  have hinv : (ρ:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ₁
  have hz : ‖((ρ:ℂ)⁻¹)‖ = (ρ:ℝ)⁻¹ := by rw [norm_inv,Complex.norm_natCast]
  have hm₀ : (1:ℝ) ≤ m := by exact_mod_cast (by have := h.factor; omega : 1 ≤ m)
  obtain ⟨hc,hc'⟩ := slotCost_large (l:=l) hC hb
  let c : ℕ → ℂ := fun i => if i = 0 then 1 else -1
  have hcn (i : ℕ) : ‖c i‖ ≤ 1 := by
    simp only [c]
    split <;> simp
  let T := ∑ i ∈ range 2, c i•∑ y ∈ Ico (x-ρ+i*ρ) (x-ρ+i*ρ+ρ), j y
  have hT : T = ∑ y ∈ Ico (x-ρ) x, j y-∑ y ∈ Ico x (x+ρ), j y := by
    simp only [T,sum_range_succ,range_zero,sum_empty,zero_add,c]
    simp [sub_eq_add_neg]
  have hdot : dot H₀ (Kpz.ThermalOrder.hat D ρ x) = ((ρ:ℂ)⁻¹)•T := by rw [hT]; exact hat_dot hd h.width x
  have hex (q : ℕ) (h₁ : 1 ≤ q) (hq : q ≤ P) := h.sum hR h₁ hq (K:=2) le_rfl c hcn (x-ρ) hx (by push_cast; linarith)
  have hnear {A : ℤ → Obs d (n+1)} (hA : Field H β l b A) (y : ℤ) (hy : y ∈ Ico (x-ρ) (x+ρ)) : Near (2*ρ) x (A y) := by
    have := mem_Ico.mp hy
    exact block_near hA.near hl (by omega) (by omega)
  have hNs : 2*(m:ℝ)^P*N ≤ slotNorm N b m P ρ ∧ 2*ρ*b ≤ slotNorm N b m P ρ := by
    unfold slotNorm
    have : 0 ≤ (ρ:ℝ)*b := by positivity
    have : 0 ≤ (m:ℝ)^P*N := by positivity
    constructor <;> linarith
  have small {r : ℝ} (hr : 0 ≤ r) : (ρ:ℝ)⁻¹*r ≤ r := mul_le_of_le_one_left hr hinv
  have hcard : ((Ico (x-ρ) (x+ρ)).card:ℝ) ≤ 2*ρ := by
    rw [Int.card_Ico,show x+ρ-(x-ρ) = ((2*ρ:ℕ):ℤ) by push_cast; ring,Int.toNat_natCast]
    push_cast
    exact le_rfl
  have hex' (q : ℕ) : ∃ W E : Obs d (n+1), (q = 0 → W = Kpz.ThermalOrder.hat D ρ x) ∧ (q ≤ P → dot H₀ W = ((ρ:ℂ)⁻¹)•T+E ∧ (gibbs H β W = 0 ∧ gibbs H β E = 0) ∧
      (deviation H β W ≤ slotCost C b l*√ρ/ρ*(ρ*lam Λ m q) ∧ deviation H β E ≤ slotCost C b l*√ρ/ρ*ε q) ∧ (Near (2*ρ) x W ∧ Near (2*ρ) x E) ∧ ‖W‖ ≤ slotNorm N b m P ρ ∧ ‖E‖ ≤ slotNorm N b m P ρ) := by
    rcases Nat.eq_zero_or_pos q with rfl | h₀
    · refine ⟨Kpz.ThermalOrder.hat D ρ x,0,fun _ => rfl,fun _ => ⟨by rw [hdot,add_zero],⟨?_,by simp [gibbs]⟩,⟨?_,?_⟩,⟨Near.sum _ _ fun y hy => (hnear hD y hy).smul _,Avoid.zero⟩,?_,?_⟩⟩
      · rw [Kpz.ThermalOrder.hat,gibbs_sum]
        exact sum_eq_zero fun y _ => by rw [gibbs_smul,hD.mean,mul_zero]
      · have k := field_size hR (by linarith) hD (Ico (x-ρ) (x+ρ)) (fun y => cutoff ρ 0 (y-x)) (fun _ _ => cutoff_norm _ _ _) hcard
        refine k.trans ?_
        have e : slotCost C b l*√ρ/ρ*(ρ*lam Λ m 0) = 8*(C*(l+1)*b)*√ρ := by rw [lam,ite_eq_left rfl,mul_one,hc']; field_simp
        rw [e]
        have h₂ := sqrt_two_mul hρ.le
        have : 0 ≤ C*(l+1)*b := by positivity
        calc _ ≤ 4*C*(l+1)*b*(3/2*√ρ) := mul_le_mul_of_nonneg_left h₂ (by positivity)
          _ ≤ _ := by nlinarith [mul_nonneg this (Real.sqrt_nonneg (ρ:ℝ))]
      · rw [dev_zero hH]
        have := h.nonneg 0
        positivity
      · have hy (y : ℤ) (_ : y ∈ Ico (x-ρ) (x+ρ)) : ‖cutoff ρ 0 (y-x)•D y‖ ≤ b := by
          rw [norm_smul]
          exact (mul_le_mul (cutoff_norm _ _ _) (hD.norm y) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        refine (norm_sum_le_of_le _ hy).trans ?_
        rw [sum_const,nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hcard (by linarith)).trans hNs.2
      · rw [norm_zero]
        exact (by positivity : 0 ≤ 2*(m:ℝ)^P*N).trans hNs.1
    · by_cases hq : q ≤ P
      · obtain ⟨W,E,k₁,k₂,k₃,k₄,k₅,k₆⟩ := hex q h₀ hq
        have hN' : 0 ≤ 2*(m:ℝ)^P*N := by positivity
        refine ⟨((ρ:ℂ)⁻¹)•W,((ρ:ℂ)⁻¹)•E,fun h₁ => by omega,fun _ => ⟨by rw [map_smul,k₁,smul_add],⟨by rw [gibbs_smul,k₂.1,mul_zero],by rw [gibbs_smul,k₂.2,mul_zero]⟩,⟨?_,?_⟩,⟨(?_ : Near (2*ρ) x W).smul _,(?_ : Near (2*ρ) x E).smul _⟩,?_,?_⟩⟩
        · rw [dev_smul hH,hz,lam,ite_eq_right (by omega)]
          have hΛ : 0 ≤ Λ*(ρ/(m:ℝ)^q) := by have := h.one_le; positivity
          have h₂ : 3*√(2*ρ) ≤ slotCost C b l*√ρ := by nlinarith [sqrt_two_mul hρ.le,Real.sqrt_nonneg (ρ:ℝ)]
          calc _ ≤ (ρ:ℝ)⁻¹*(slotCost C b l*√ρ*(Λ*(ρ/(m:ℝ)^q))) := mul_le_mul_of_nonneg_left (k₃.1.trans (mul_le_mul_of_nonneg_right h₂ hΛ)) (by positivity)
            _ = _ := by ring
        · rw [dev_smul hH,hz]
          have h₂ : 3*√(2*ρ) ≤ slotCost C b l*√ρ := by nlinarith [sqrt_two_mul hρ.le,Real.sqrt_nonneg (ρ:ℝ)]
          calc _ ≤ (ρ:ℝ)⁻¹*(slotCost C b l*√ρ*ε q) := mul_le_mul_of_nonneg_left (k₃.2.trans (mul_le_mul_of_nonneg_right h₂ (h.nonneg q))) (by positivity)
            _ = _ := by ring
        · intro i hi
          have hi' : 2*(ρ:ℝ) < |(i.val:ℝ)-x| := hi
          rcases lt_abs.mp hi' with hi' | hi'
          · exact k₄.1 i (by push_cast; linarith)
          · exact k₅.1 i (by push_cast; linarith)
        · intro i hi
          have hi' : 2*(ρ:ℝ) < |(i.val:ℝ)-x| := hi
          rcases lt_abs.mp hi' with hi' | hi'
          · exact k₄.2 i (by push_cast; linarith)
          · exact k₅.2 i (by push_cast; linarith)
        · rw [norm_smul,hz]
          exact ((mul_le_mul_of_nonneg_left k₆.1 (by positivity)).trans (small hN')).trans hNs.1
        · rw [norm_smul,hz]
          exact ((mul_le_mul_of_nonneg_left k₆.2 (by positivity)).trans (small hN')).trans hNs.1
      · exact ⟨0,0,fun h₁ => by omega,fun hc => (hq hc).elim⟩
  choose V E hV₀ hV using hex'
  have hb₀ : 0 < b := by linarith
  refine ⟨((ρ:ℂ)⁻¹)•T,V,E,⟨fun q hq => (hV q hq).1,⟨?_,fun q hq => (hV q hq).2.2.2.1⟩,⟨?_,fun q hq => (hV q hq).2.1⟩,⟨?_,fun q hq => (hV q hq).2.2.1⟩,⟨?_,fun q hq => (hV q hq).2.2.2.2⟩⟩,hV₀ 0 rfl⟩
  · rw [hT]
    exact (Avoid.sub (Near.sum _ _ fun y hy => hnear hj y (mem_Ico.mpr (by have := mem_Ico.mp hy; omega))) (Near.sum _ _ fun y hy => hnear hj y (mem_Ico.mpr (by have := mem_Ico.mp hy; omega)))).smul _
  · rw [gibbs_smul,hT,gibbs_sub,gibbs_sum,gibbs_sum,sum_eq_zero fun y _ => hj.mean y,sum_eq_zero fun y _ => hj.mean y,sub_zero,mul_zero]
  · have k (a : ℤ) := field_size hR hb₀ hj (Ico a (a+ρ)) (fun _ => 1) (fun _ _ => norm_one.le) (T:=ρ) (by rw [Int.card_Ico]; simp)
    simp only [one_smul] at k
    have k₁ := k (x-ρ)
    rw [sub_add_cancel] at k₁
    rw [dev_smul hH,hz,hT]
    calc _ ≤ (ρ:ℝ)⁻¹*(4*C*(l+1)*b*√ρ+4*C*(l+1)*b*√ρ) := mul_le_mul_of_nonneg_left ((dev_sub hH _ _).trans (add_le_add k₁ (k x))) (by positivity)
      _ = _ := by rw [← hc']; ring
  · have k (a c : ℤ) (h₁ : c = a+ρ) : ‖∑ y ∈ Ico a c, j y‖ ≤ ρ*b := by
      refine (norm_sum_le_of_le _ fun y _ => hj.norm y).trans_eq ?_
      rw [sum_const,Int.card_Ico,nsmul_eq_mul,h₁]
      simp
    rw [norm_smul,hz,hT]
    have k₃ := (norm_sub_le _ _).trans (add_le_add (k (x-ρ) x (by ring)) (k x (x+ρ) rfl))
    exact ((mul_le_mul_of_nonneg_left k₃ (by positivity)).trans (small (by positivity))).trans (by linarith [hNs.2])

end Kpz.ThermalOrder
