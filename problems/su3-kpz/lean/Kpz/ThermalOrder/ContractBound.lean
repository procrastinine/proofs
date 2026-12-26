import Kpz.ThermalOrder.Contract

/-!
# Bounds after a contraction

What remains of the product of a centred ordered pair with a sum of charges consists of products of three separated operators, the means of the two contractions, products of two separated operators
whose coefficients have a small Euclidean norm, and exponentially small terms.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.ThermalState Kpz.ThermalTransport
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ} [NeZero d] {H : Obs d (n+1)} {β : ℝ} {A B D : ℤ → Obs d (n+1)} {l L : ℕ} {b b' : ℝ}

omit [NeZero d] in
theorem Near.sum {l : ℝ} {x : ℝ} {J : Type*} (s : Finset J) (f : J → Obs d n) (h : ∀ j ∈ s, Near l x (f j)) : Near l x (∑ j ∈ s, f j) := Avoid.sum s f h

omit [NeZero d] in
theorem Near.mono {l l' x : ℝ} {X : Obs d n} (h : Near l x X) (hl : l ≤ l') : Near l' x X := Avoid.mono h fun _ hi => hl.trans_lt hi

omit [NeZero d] in
theorem Near.move {l l' x y : ℝ} {X : Obs d n} (h : Near l x X) (hl : l+|x-y| ≤ l') : Near l' y X := Avoid.mono h fun i hi => by
  have : |(i.val:ℝ)-y| ≤ |(i.val:ℝ)-x|+|x-y| := abs_sub_le _ _ _
  linarith

omit [NeZero d] in
theorem Near.sym {l x : ℝ} {X Y : Obs d n} (hx : Near l x X) (hy : Near l x Y) : Near l x (sym X Y) := ((Avoid.mul hx hy).add (Avoid.mul hy hx)).smul _

omit [NeZero d] in
theorem sym_norm (X Y : Obs d n) : ‖sym X Y‖ ≤ ‖X‖*‖Y‖ := by
  rw [sym_apply,norm_smul]
  have h₁ := norm_add_le (X*Y) (Y*X)
  have h₂ := norm_mul_le X Y
  have h₃ := norm_mul_le Y X
  norm_num
  linarith

theorem box_card (n : ℕ) : (box n).card = n+3 := by
  rw [box,Int.card_Icc]
  omega

theorem close_card (n L : ℕ) (x : ℤ) : (close n L x).card ≤ 2*L := by
  refine (card_le_card (t:=Ioo (x-L) (x+L)) fun z hz => ?_).trans ?_
  · have := abs_lt.mp (mem_filter.mp hz).2
    exact mem_Ioo.mpr ⟨by omega,by omega⟩
  · rw [Int.card_Ioo]
    omega

omit [NeZero d] in
theorem merge_near (hA : ∀ x : ℤ, Near l x (A x)) (hD : ∀ x : ℤ, Near l x (D x)) (x : ℤ) : Near ((l+L:ℕ):ℝ) x (merge L A D x) := by
  refine Near.sum _ _ fun z hz => ((hA x).mono (by push_cast; linarith [show (0:ℝ) ≤ L from Nat.cast_nonneg L])).sym ((hD z).move ?_)
  have h := (mem_filter.mp hz).2
  have : |(z:ℝ)-x| ≤ L := by exact_mod_cast h.le
  push_cast
  linarith

omit [NeZero d] in
theorem merge_norm (hb : 0 ≤ b) (hA : ∀ x, ‖A x‖ ≤ b) (hD : ∀ x, ‖D x‖ ≤ b) (x : ℤ) : ‖merge L A D x‖ ≤ 2*L*b^2 := by
  refine (norm_sum_le_of_le _ fun z _ => (sym_norm _ _).trans (mul_le_mul (hA x) (hD z) (norm_nonneg _) hb)).trans ?_
  rw [sum_const,nsmul_eq_mul,← sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast close_card n L x) (sq_nonneg _)

/-- The product of three separated operators, summed with coefficients that depend on their distances. -/
def cubic (L : ℕ) (F : ℤ → ℂ) (k : ℤ → ℤ → ℂ) (A B D : ℤ → Obs d (n+1)) : Obs d (n+1) :=
  ∑ x ∈ box n, ∑ y ∈ box n, ∑ z ∈ far n L x y, (F x*k (y-x) (z-x))•(A x*B y*D z)

/-- The exact form of the remainder. -/
theorem contract_eq (hA : ∀ x : ℤ, Near l x (A x)) (hB : ∀ x : ℤ, Near l x (B x)) (hD : ∀ x : ℤ, Near l x (D x)) (hL : 2*l < L) (F a g : ℤ → ℂ) (c : ℂ)
    (ha : ∀ r, a r ≠ 0 → 2*(L:ℤ) ≤ |r|) (hg : ∀ r, a r ≠ 0 → ∀ s : ℤ, |s| < L ∨ |s-r| < L → g s = c) (p : ℤ → ℂ) :
    ∑ x ∈ box n, F x•sym (row a A B x-p x•1) (around g D x) = cubic L F (fun r s => a r*g s) A B D+
      c•(∑ x ∈ box n, ∑ y ∈ box n, (F x*a (y-x))•(merge L A D x*B y)+∑ x ∈ box n, ∑ y ∈ box n, (F x*a (y-x))•(A x*merge L B D y))-
      ∑ x ∈ box n, (F x*p x)•around g D x := by
  have hone (G : Obs d (n+1)) : sym (1 : Obs d (n+1)) G = G := by
    rw [sym_apply,one_mul,mul_one,← two_smul ℂ,smul_smul]
    norm_num
  have h (x y : ℤ) : (F x*a (y-x))•sym (A x*B y) (around g D x) = ∑ z ∈ far n L x y, (F x*(a (y-x)*g (z-x)))•(A x*B y*D z)+
      c•((F x*a (y-x))•(merge L A D x*B y)+(F x*a (y-x))•(A x*merge L B D y)) := by
    by_cases h₀ : a (y-x) = 0
    · simp [h₀]
    · have h₁ : 2*(L:ℤ) ≤ |x-y| := by
        rw [abs_sub_comm]
        exact ha _ h₀
      rw [around,third hA hB hD hL h₁ (fun z => g (z-x)) c fun z hz => hg _ h₀ _ (hz.imp id fun e => by rwa [show z-x-(y-x) = z-y by ring]),smul_add,smul_sum]
      congr 1
      · exact sum_congr rfl fun z _ => by rw [smul_smul,mul_assoc]
      · rw [smul_comm,← smul_add]
  have hx (x : ℤ) : F x•sym (row a A B x-p x•1) (around g D x) = ∑ y ∈ box n, (F x*a (y-x))•sym (A x*B y) (around g D x)-(F x*p x)•around g D x := by
    rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,hone,row,map_sum,LinearMap.sum_apply,smul_sub,smul_sum,smul_smul]
    refine congrArg₂ (·-·) ?_ rfl
    refine sum_congr rfl fun y _ => ?_
    rw [map_smul,LinearMap.smul_apply,smul_smul]
  rw [sum_congr rfl fun x _ => hx x,sum_sub_distrib]
  refine congrArg₂ (·-·) ?_ rfl
  rw [sum_congr rfl fun x _ => sum_congr rfl fun y _ => h x y]
  simp only [sum_add_distrib,← smul_sum]
  rfl

omit [NeZero d] in
theorem Field.mono {l' : ℕ} (h : Field H β l b A) (hl : l ≤ l') (hb : b ≤ b') : Field H β l' b' A :=
  ⟨fun x => (h.near x).mono (by exact_mod_cast hl),fun x => (h.norm x).trans hb,h.mean⟩

/-- The centred contraction is again a family of local operators with mean zero. -/
theorem merge_field (hH : Hᴴ = H) (hb : 0 ≤ b) (hA : Field H β l b A) (hD : Field H β l b D) (L : ℕ) :
    Field H β (l+L) (4*L*b^2) fun x => centered H β (merge L A D x) :=
  ⟨fun x => (merge_near hA.near hD.near x).centered H β,fun x => (centered_norm hH _).trans (by have := merge_norm (L:=L) hb hA.norm hD.norm x; linarith),
    fun x => centered_mean hH _⟩

theorem double_norm (u : ℤ → ℤ → Obs d (n+1)) {t : ℝ} (ht : ∀ x y, ‖u x y‖ ≤ t) : ‖∑ x ∈ box n, ∑ y ∈ box n, u x y‖ ≤ (n+3)^2*t := by
  refine (norm_sum_le_of_le _ fun x _ => (norm_sum_le_of_le _ fun y _ => ht x y).trans_eq (by rw [sum_const,nsmul_eq_mul,box_card])).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,box_card]
  push_cast
  ring

theorem Rates.pairs {C κ : ℝ} (h : Rates H β C κ) {b₁ b₂ : ℝ} (hA : Field H β l b₁ A) (hB : Field H β l b₂ B) (h₁ : 0 < b₁) (h₂ : 0 < b₂) {S : ℝ} (hS : 8*l < S) (F : ℤ → ℂ) (a : ℤ → ℤ → ℂ)
    (ha : ∀ x y, F x ≠ 0 → a x y ≠ 0 → S ≤ |((y-x:ℤ):ℝ)|) (hs : (n+3)^2*Real.exp (-(κ*(S/4-2*l))) ≤ 1) {α Φ : ℝ} (hα : ∀ x, ∑ y ∈ box n, ‖a x y‖^2 ≤ α) (hα₀ : 0 ≤ α)
    (hΦ : ∑ x ∈ box n, ‖F x‖^2 ≤ Φ) :
    deviation H β (∑ x ∈ box n, ∑ y ∈ box n, (F x*a x y)•(A x*B y)) ≤ 2*C*(l+1)^2*(b₁*b₂)*√(Φ*α) := by
  have hw := h.pair hA hB h₁ h₂ hS (box n ×ˢ box n) (fun p => F p.1*a p.1 p.2) (fun p _ hp => by
    have := ha p.1 p.2 (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp)
    rwa [← neg_sub p.2,Int.cast_neg,abs_neg]) (by
      rw [card_product,box_card]
      refine le_trans (le_of_eq ?_) hs
      push_cast
      ring)
  rw [sum_product,sum_product] at hw
  have hC := h.one_le
  refine hw.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
  calc _ = ∑ x ∈ box n, ‖F x‖^2*∑ y ∈ box n, ‖a x y‖^2 := sum_congr rfl fun x _ => by
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by rw [norm_mul,mul_pow]
    _ ≤ ∑ x ∈ box n, ‖F x‖^2*α := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hα x) (sq_nonneg _)
    _ = (∑ x ∈ box n, ‖F x‖^2)*α := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hΦ hα₀

theorem contract_bound {C κ : ℝ} (h : Rates H β C κ) (hA : Field H β l b A) (hB : Field H β l b B) (hD : Field H β l b D) (hb : 1 ≤ b) (hL : 2*l < L) (F a g : ℤ → ℂ) (c : ℂ)
    (hF : ∀ x, ‖F x‖ ≤ 1) (ha₁ : ∀ r, ‖a r‖ ≤ 1) (hg₁ : ∀ s, ‖g s‖ ≤ 1) (ha : ∀ r, a r ≠ 0 → 2*(L:ℤ) ≤ |r|)
    (hg : ∀ r, a r ≠ 0 → ∀ s : ℤ, |s| < L ∨ |s-r| < L → g s = c) {S : ℝ} (hS : 8*(l+L:ℕ) < S) (haS : ∀ r, a r ≠ 0 → S ≤ |(r:ℝ)|)
    (hs : (n+3)^2*Real.exp (-(κ*(S/4-2*(l+L:ℕ)))) ≤ 1) {α Φ : ℝ} (hα : ∀ x, ∑ y ∈ box n, ‖a (y-x)‖^2 ≤ α) (hα₀ : 0 ≤ α) (hΦ : ∑ x ∈ box n, ‖F x‖^2 ≤ Φ)
    {τ σ : ℝ} (hτ₀ : 0 ≤ τ) (hσ₀ : 0 ≤ σ) (hτ : ∀ x y, a (y-x) ≠ 0 → ‖gibbs H β (A x*B y)‖ ≤ τ) {u v : ℂ}
    (hu : ∀ x, F x ≠ 0 → ‖gibbs H β (merge L A D x)-u‖ ≤ σ) (hv : ∀ x y, F x ≠ 0 → a (y-x) ≠ 0 → ‖gibbs H β (merge L B D y)-v‖ ≤ σ) :
    deviation H β (∑ x ∈ box n, F x•sym (row a A B x-gibbs H β (row a A B x)•1) (around g D x)-cubic L F (fun r s => a r*g s) A B D-
      c•∑ x ∈ box n, ∑ y ∈ box n, (F x*a (y-x))•(u•B y+v•A x)) ≤
      ‖c‖*(16*C*((l+L:ℕ)+1)^2*(L*b^3)*√(Φ*α)+2*(n+3)^2*σ*b)+(n+3)^3*τ*b := by
  have hH := h.herm
  have hb₀ : 0 < b := by linarith
  have hL₀ : 0 < (L:ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hn : (0:ℝ) ≤ n+3 := by positivity
  let A' := fun x => centered H β (merge L A D x)
  let B' := fun x => centered H β (merge L B D x)
  have fA : Field H β (l+L) (4*L*b^2) A' := merge_field hH hb₀.le hA hD L
  have fB : Field H β (l+L) (4*L*b^2) B' := merge_field hH hb₀.le hB hD L
  have eA (x : ℤ) : merge L A D x = A' x+gibbs H β (merge L A D x)•1 := (sub_add_cancel _ _).symm
  have eB (x : ℤ) : merge L B D x = B' x+gibbs H β (merge L B D x)•1 := (sub_add_cancel _ _).symm
  have hs' (x y : ℤ) (_ : F x ≠ 0) (hy : a (y-x) ≠ 0) : S ≤ |((y-x:ℤ):ℝ)| := haS _ hy
  have k₁ := h.pairs fA (hB.mono (l' := l+L) (Nat.le_add_right _ _) le_rfl) (by positivity) hb₀ hS F (fun x y => a (y-x)) hs' hs hα hα₀ hΦ
  have k₂ := h.pairs (hA.mono (l' := l+L) (Nat.le_add_right _ _) le_rfl) fB hb₀ (by positivity) hS F (fun x y => a (y-x)) hs' hs hα hα₀ hΦ
  let E₁ := ∑ x ∈ box n, ∑ y ∈ box n, ((F x*a (y-x))*(gibbs H β (merge L A D x)-u))•B y
  let E₂ := ∑ x ∈ box n, ∑ y ∈ box n, ((F x*a (y-x))*(gibbs H β (merge L B D y)-v))•A x
  let E₃ := ∑ x ∈ box n, ∑ z ∈ box n, ((F x*gibbs H β (row a A B x))*g (z-x))•D z
  have small (x y : ℤ) (z : ℂ) (X : Obs d (n+1)) (hX : ‖X‖ ≤ b) (hz : F x ≠ 0 → a (y-x) ≠ 0 → ‖z‖ ≤ σ) : ‖((F x*a (y-x))*z)•X‖ ≤ σ*b := by
    by_cases h₀ : F x*a (y-x) = 0
    · rw [h₀,zero_mul,zero_smul,norm_zero]
      positivity
    · rw [norm_smul]
      refine mul_le_mul ?_ hX (norm_nonneg _) hσ₀
      rw [norm_mul,norm_mul]
      calc _ ≤ 1*1*σ := mul_le_mul (mul_le_mul (hF x) (ha₁ _) (norm_nonneg _) zero_le_one) (hz (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)) (norm_nonneg _) (by norm_num)
        _ = σ := by ring
  have k₃ : ‖E₁‖ ≤ (n+3)^2*(σ*b) := double_norm _ fun x y => small x y _ _ (hB.norm y) fun h₁ _ => hu x h₁
  have k₄ : ‖E₂‖ ≤ (n+3)^2*(σ*b) := double_norm _ fun x y => small x y _ _ (hA.norm x) fun h₁ h₂ => hv x y h₁ h₂
  have hrow (x : ℤ) : ‖gibbs H β (row a A B x)‖ ≤ (n+3)*τ := by
    rw [row,gibbs_sum]
    refine (norm_sum_le_of_le (n:=fun _ => τ) _ fun y _ => ?_).trans_eq (by rw [sum_const,nsmul_eq_mul,box_card]; push_cast; ring)
    rw [gibbs_smul,norm_mul]
    by_cases h₀ : a (y-x) = 0
    · rw [h₀,norm_zero,zero_mul]
      exact hτ₀
    · calc _ ≤ 1*τ := mul_le_mul (ha₁ _) (hτ x y h₀) (norm_nonneg _) zero_le_one
        _ = τ := one_mul τ
  have k₅ : ‖E₃‖ ≤ (n+3)^2*((n+3)*τ*b) := double_norm _ fun x z => by
    rw [norm_smul,norm_mul,norm_mul]
    calc _ ≤ 1*((n+3)*τ)*1*b := by
          refine mul_le_mul (mul_le_mul (mul_le_mul (hF x) (hrow x) (norm_nonneg _) zero_le_one) (hg₁ _) (norm_nonneg _) (by positivity)) (hD.norm z) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have he : ∑ x ∈ box n, F x•sym (row a A B x-gibbs H β (row a A B x)•1) (around g D x)-cubic L F (fun r s => a r*g s) A B D-
      c•∑ x ∈ box n, ∑ y ∈ box n, (F x*a (y-x))•(u•B y+v•A x) =
      c•(∑ x ∈ box n, ∑ y ∈ box n, (F x*a (y-x))•(A' x*B y)+∑ x ∈ box n, ∑ y ∈ box n, (F x*a (y-x))•(A x*B' y)+(E₁+E₂))-E₃ := by
    rw [contract_eq hA.near hB.near hD.near hL F a g c ha hg]
    have e₁ : ∑ x ∈ box n, ∑ y ∈ box n, (F x*a (y-x))•(merge L A D x*B y) = ∑ x ∈ box n, ∑ y ∈ box n, (F x*a (y-x))•(A' x*B y)+E₁+∑ x ∈ box n, ∑ y ∈ box n, (F x*a (y-x))•(u•B y) := by
      simp only [E₁,← sum_add_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      conv_lhs => rw [eA x]
      rw [add_mul,smul_mul_assoc,one_mul,smul_add,smul_smul,smul_smul,add_assoc,← add_smul,mul_sub,sub_add_cancel]
    have e₂ : ∑ x ∈ box n, ∑ y ∈ box n, (F x*a (y-x))•(A x*merge L B D y) = ∑ x ∈ box n, ∑ y ∈ box n, (F x*a (y-x))•(A x*B' y)+E₂+∑ x ∈ box n, ∑ y ∈ box n, (F x*a (y-x))•(v•A x) := by
      simp only [E₂,← sum_add_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      conv_lhs => rw [eB y]
      rw [mul_add,mul_smul_comm,mul_one,smul_add,smul_smul,smul_smul,add_assoc,← add_smul,mul_sub,sub_add_cancel]
    have e₃ : ∑ x ∈ box n, (F x*gibbs H β (row a A B x))•around g D x = E₃ := by
      refine sum_congr rfl fun x _ => ?_
      rw [around,smul_sum]
      exact sum_congr rfl fun z _ => by rw [smul_smul]
    rw [e₁,e₂,e₃]
    simp only [smul_add,sum_add_distrib]
    abel
  rw [he]
  refine (dev_sub hH _ _).trans ?_
  rw [dev_smul hH]
  have k₆ : deviation H β (∑ x ∈ box n, ∑ y ∈ box n, (F x*a (y-x))•(A' x*B y)+∑ x ∈ box n, ∑ y ∈ box n, (F x*a (y-x))•(A x*B' y)+(E₁+E₂)) ≤
      16*C*((l+L:ℕ)+1)^2*(L*b^3)*√(Φ*α)+2*(n+3)^2*σ*b := by
    refine (deviation_sum _ _ _ _ hH).trans ((add_le_add ((deviation_sum _ _ _ _ hH).trans (add_le_add k₁ k₂)) ((dev_norm hH _).trans ((norm_add_le _ _).trans (add_le_add k₃ k₄)))).trans (le_of_eq ?_))
    ring
  have k₇ := (dev_norm (β:=β) hH E₃).trans k₅
  calc _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left k₆ (norm_nonneg c)) k₇
    _ = _ := by ring

end Kpz.ThermalOrder
