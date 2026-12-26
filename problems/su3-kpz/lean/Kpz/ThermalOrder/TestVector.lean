import Kpz.ThermalOrder.Exchange

/-!
# A slowly moving vector from truncated ordered pairs

The ordered pairs with a cutoff on a long block form a vector whose derivative consists of terms at the two ends of the block and of the products of a current with the charge at the distance of the
cutoff. After the correction of these products the derivative is small on the scale of the inverse cutoff.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology

variable {d n : ℕ} [NeZero d]

section Rows
variable {H : Obs d (n+1)} {β C κ b : ℝ} {l L R : ℕ} {A B : ℤ → Obs d (n+1)}

/-- The fluctuations of a weighted sum of products of two operators at the distances selected by the coefficients `a`. The coefficients are at most `α`, and their squares add up to at most `4Φ^2`. -/
theorem row_sum (hr : Rates H β C κ) (hA : Field H β l b A) (hB : Field H β l b B) (hb : 1 ≤ b) (hL : 8*l < L) (hs : (n+3)^2*Real.exp (-(κ*((L:ℝ)/4-2*l))) ≤ 1) {a : ℤ → ℂ} {α Φ : ℝ} (hα : 0 < α) (hΦ : 0 ≤ Φ)
    (ha : ∀ r, ‖a r‖ ≤ α) (ha' : ∀ r, a r ≠ 0 → 0 ≤ r) (hsq : ∀ t : Finset ℤ, ∑ r ∈ t, ‖a r‖^2 ≤ (2*Φ)^2) {s : Finset ℤ} (hsb : s ⊆ box n) (F : ℤ → ℂ) :
    deviation H β (∑ x ∈ s, F x•row a A B x) ≤ 28*C*(l+1)^2*b^2*(L^2*α+Φ)*√(∑ x ∈ s, ‖F x‖^2) := by
  have hC := hr.one_le
  have hb₀ : 0 < b := by linarith
  have hL₁ : (l:ℝ)+1 ≤ L := by exact_mod_cast (by omega : l+1 ≤ L)
  have hl₀ : (0:ℝ) ≤ l := Nat.cast_nonneg l
  have hL₀ : (1:ℝ) ≤ L := by linarith
  let f (r : ℤ) : ℂ := if r < L then a r else 0
  let g (r : ℤ) : ℂ := if r < L then 0 else a r
  let Ψ := √(∑ x ∈ s, ‖F x‖^2)
  have hΨ : 0 ≤ Ψ := Real.sqrt_nonneg _
  have hf (r : ℤ) (h : f r ≠ 0) : |r| ≤ L := by
    simp only [f] at h
    split at h
    · have := ha' r h
      rw [abs_of_nonneg (by omega)]
      omega
    · exact absurd rfl h
  have hf₁ (r : ℤ) : ‖f r‖ ≤ α := by
    simp only [f]
    split
    · exact ha r
    · rw [norm_zero]
      exact hα.le
  have hg₁ (r : ℤ) : ‖g r‖ ≤ ‖a r‖ := by
    simp only [g]
    split
    · rw [norm_zero]
      exact norm_nonneg _
    · exact le_rfl
  have e : ∑ x ∈ s, F x•row a A B x = ∑ x ∈ s, F x•row f A B x+∑ z ∈ s ×ˢ box n, (F z.1*g (z.2-z.1))•(A z.1*B z.2) := by
    rw [sum_product,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [mul_smul]
    rw [← smul_sum,← smul_add,row,row,← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun y _ => ?_)
    simp only [f,g]
    split
    · rw [zero_smul,add_zero]
    · rw [zero_smul,zero_add]
  have hrow (x : ℤ) : ‖row f A B x‖ ≤ (2*L+1)*(α*b^2) := by
    refine window_sum _ x (fun y => ?_) fun y hy => hf _ (left_ne_zero_of_smul hy)
    rw [norm_smul]
    calc _ ≤ α*(b*b) := mul_le_mul (hf₁ _) ((norm_mul_le _ _).trans (mul_le_mul (hA.norm x) (hB.norm y) (norm_nonneg _) hb₀.le)) (norm_nonneg _) hα.le
      _ = _ := by ring
  have h₁ := hr.locals (l:=l+L) (b:=(2*L+1)*(α*b^2)) (row_near hA.near hB.near hf) (by positivity) hrow s F
  have h₂ := hr.pair hA hB hb₀ hb₀ (S:=L) (by exact_mod_cast hL) (s ×ˢ box n) (fun z => F z.1*g (z.2-z.1)) (fun z _ hz => by
    have h₃ : (L:ℤ) ≤ z.2-z.1 := by
      by_contra hc
      exact right_ne_zero_of_mul hz (ite_eq_left (not_le.mp hc))
    have h₄ : (L:ℤ) ≤ |z.1-z.2| := by
      rw [abs_sub_comm]
      exact h₃.trans (le_abs_self _)
    exact_mod_cast h₄) (by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hs
    have : (s ×ˢ box n).card ≤ (n+3)^2 := by
      rw [card_product,sq,box_card]
      exact Nat.mul_le_mul_right _ ((card_le_card hsb).trans_eq (box_card n))
    exact_mod_cast this)
  have h₃ : ∑ z ∈ s ×ˢ box n, ‖F z.1*g (z.2-z.1)‖^2 ≤ (2*Φ*Ψ)^2 := by
    rw [sum_product,mul_pow,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),mul_sum]
    refine sum_le_sum fun x _ => ?_
    simp only [norm_mul,mul_pow]
    rw [← mul_sum,mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h₄ : ∑ y ∈ box n, ‖g (y-x)‖^2 = ∑ r ∈ (box n).image (·-x), ‖g r‖^2 := by rw [sum_image fun u _ v _ h => by simpa using h]
    rw [h₄]
    exact (sum_le_sum fun r _ => pow_le_pow_left₀ (norm_nonneg _) (hg₁ r) 2).trans ((hsq _).trans_eq (mul_pow _ _ 2))
  rw [e]
  refine (deviation_sum _ _ _ _ hr.herm).trans ((add_le_add h₁ h₂).trans ?_)
  have r₂ : √(∑ z ∈ s ×ˢ box n, ‖F z.1*g (z.2-z.1)‖^2) ≤ 2*Φ*Ψ := Real.sqrt_le_iff.mpr ⟨by positivity,h₃⟩
  have q₁ : 4*C*(((l+L:ℕ):ℝ)+1)*((2*L+1)*(α*b^2))*Ψ ≤ 28*C*(l+1)^2*b^2*(L^2*α*Ψ) := by
    have k₁ : ((l+L:ℕ):ℝ)+1 ≤ 2*L := by push_cast; linarith
    have k₂ : (2*(L:ℝ)+1) ≤ 3*L := by linarith
    have k₃ : (1:ℝ) ≤ (l+1)^2 := one_le_pow₀ (by linarith)
    calc _ ≤ 4*C*(2*L)*((3*L)*(α*b^2))*Ψ := by gcongr
      _ = 24*C*1*b^2*(L^2*α*Ψ) := by ring
      _ ≤ _ := by gcongr; norm_num
  have q₂ : 2*C*(l+1)^2*(b*b)*√(∑ z ∈ s ×ˢ box n, ‖F z.1*g (z.2-z.1)‖^2) ≤ 28*C*(l+1)^2*b^2*(Φ*Ψ) := by
    calc _ ≤ 2*C*(l+1)^2*(b*b)*(2*Φ*Ψ) := by gcongr
      _ = 4*(C*(l+1)^2*b^2*(Φ*Ψ)) := by ring
      _ ≤ 28*(C*(l+1)^2*b^2*(Φ*Ψ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  exact (add_le_add q₁ q₂).trans_eq (by ring)

/-- The coefficients of a truncated pair at distances up to `2R`. -/
theorem square_support {a : ℤ → ℂ} {α : ℝ} (ha : ∀ r, ‖a r‖ ≤ α) {q M : ℕ} (ha' : ∀ r, a r ≠ 0 → (q:ℤ) ≤ r ∧ r < q+M) (t : Finset ℤ) : ∑ r ∈ t, ‖a r‖^2 ≤ M*α^2 := by
  have h (r : ℤ) : ‖a r‖^2 ≤ if r ∈ Ico (q:ℤ) (q+M) then α^2 else 0 := by
    split
    · exact pow_le_pow_left₀ (norm_nonneg _) (ha r) 2
    · rename_i hr
      by_cases h₀ : a r = 0
      · rw [h₀,norm_zero]
        norm_num
      · exact absurd (mem_Ico.mpr (ha' r h₀)) hr
  refine (sum_le_sum fun r _ => h r).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have : (t.filter (· ∈ Ico (q:ℤ) (q+M))).card ≤ M := by
    refine (card_le_card (show _ ⊆ Ico (q:ℤ) (q+M) from fun y hy => (mem_filter.mp hy).2)).trans_eq ?_
    rw [Int.card_Ico]
    omega
  exact_mod_cast this

variable {J : Type} [Fintype J] {c : J → ℂ} {u : ℤ → Obs d (n+1)} {A B : J → ℤ → Obs d (n+1)}

/-- The fluctuations of a weighted sum of truncated pairs with a local correction. -/
theorem mixed_weighted (hr : Rates H β C κ) (hA : ∀ i, Field H β l b (A i)) (hB : ∀ i, Field H β l b (B i)) (hb : 1 ≤ b) (hc : ∀ i, ‖c i‖ ≤ b) (hu : ∀ x : ℤ, Near l x (u x)) (hu' : ∀ x, ‖u x‖ ≤ b) (hL : 8*l < L)
    (hs : (n+3)^2*Real.exp (-(κ*((L:ℝ)/4-2*l))) ≤ 1) {a : ℤ → ℂ} (ha : ∀ r, ‖a r‖ ≤ 1) (ha' : ∀ r, a r ≠ 0 → 1 ≤ r ∧ r ≤ 2*R) {s : Finset ℤ} (hsb : s ⊆ box n) (F : ℤ → ℂ) :
    deviation H β (∑ x ∈ s, F x•mixed c u a A B x) ≤ 28*(1+Fintype.card J)*C*(l+1)^2*b^3*(L^2+√R)*√(∑ x ∈ s, ‖F x‖^2) := by
  have hC := hr.one_le
  have hb₀ : 0 < b := by linarith
  have hL₀ : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  let Ψ := √(∑ x ∈ s, ‖F x‖^2)
  let q := (L^2+√R)*Ψ
  have hΨ : 0 ≤ Ψ := Real.sqrt_nonneg _
  have hq : 0 ≤ q := by positivity
  have hsq (t : Finset ℤ) : ∑ r ∈ t, ‖a r‖^2 ≤ (2*√(R:ℝ))^2 := by
    refine (square_support ha (q:=1) (M:=2*R) (fun r hr => ⟨by have := (ha' r hr).1; push_cast; exact this,by have := (ha' r hr).2; push_cast; omega⟩) t).trans ?_
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    linarith [show (0:ℝ) ≤ R from Nat.cast_nonneg R]
  have e : ∑ x ∈ s, F x•mixed c u a A B x = ∑ x ∈ s, F x•u x+∑ i, c i•∑ x ∈ s, F x•row a (A i) (B i) x := by
    simp only [mixed,smul_add,sum_add_distrib,smul_sum]
    rw [sum_comm (s:=univ)]
    refine congrArg _ (sum_congr rfl fun x _ => sum_congr rfl fun i _ => smul_comm _ _ _)
  have h₁ := hr.locals hu hb₀ hu' s F
  have q₁ : 4*C*(l+1)*b*Ψ ≤ 28*C*(l+1)^2*b^3*q := by
    have k₁ : (l:ℝ)+1 ≤ (l+1)^2 := le_self_pow₀ (by linarith [show (0:ℝ) ≤ l from Nat.cast_nonneg l]) (by norm_num)
    have k₂ : b ≤ b^3 := le_self_pow₀ hb (by norm_num)
    have k₃ : Ψ ≤ q := le_mul_of_one_le_left hΨ ((one_le_pow₀ hL₀).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
    calc _ ≤ 4*C*(l+1)^2*b^3*q := by gcongr
      _ ≤ _ := by gcongr; norm_num
  rw [e]
  refine (deviation_sum _ _ _ _ hr.herm).trans ((add_le_add (h₁.trans q₁) ((dev_sum hr.herm _ _).trans (sum_le_sum (g:=fun _ => 28*C*(l+1)^2*b^3*q) fun i _ => ?_))).trans_eq ?_)
  · rw [dev_smul hr.herm]
    have := row_sum hr (hA i) (hB i) hb hL hs one_pos (Real.sqrt_nonneg _) ha (fun r hr => by have := (ha' r hr).1; omega) hsq hsb F
    calc _ ≤ b*(28*C*(l+1)^2*b^2*(L^2*1+√R)*Ψ) := mul_le_mul (hc i) this (dev_nonneg _ _ _) hb₀.le
      _ = _ := by simp only [q]; ring
  · rw [sum_const,card_univ,nsmul_eq_mul]
    simp only [q,Ψ]
    ring

theorem mixed_sum (hr : Rates H β C κ) (hA : ∀ i, Field H β l b (A i)) (hB : ∀ i, Field H β l b (B i)) (hb : 1 ≤ b) (hc : ∀ i, ‖c i‖ ≤ b) (hu : ∀ x : ℤ, Near l x (u x)) (hu' : ∀ x, ‖u x‖ ≤ b) (hL : 8*l < L)
    (hs : (n+3)^2*Real.exp (-(κ*((L:ℝ)/4-2*l))) ≤ 1) {a : ℤ → ℂ} (ha : ∀ r, ‖a r‖ ≤ 1) (ha' : ∀ r, a r ≠ 0 → 1 ≤ r ∧ r ≤ 2*R) {s : Finset ℤ} (hsb : s ⊆ box n) :
    deviation H β (∑ x ∈ s, mixed c u a A B x) ≤ 28*(1+Fintype.card J)*C*(l+1)^2*b^3*(L^2*√(s.card:ℝ)+√(s.card*R)) := by
  have h := mixed_weighted hr hA hB hb hc hu hu' hL hs ha ha' hsb fun _ => 1
  simp only [one_smul,norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  refine h.trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

end Rows

theorem sum_telescope {M : Type*} [AddCommGroup M] (f : ℤ → M) (a : ℤ) (m : ℕ) : ∑ x ∈ Ico a (a+m), (f x-f (x+1)) = f a-f (a+m) := by
  have h := sum_blocks (fun x => f x-f (x+1)) a 1 m
  simp only [Nat.cast_one,mul_one] at h
  rw [h]
  have e (i : ℕ) : ∑ y ∈ Ico (a+i) (a+i+1), (f y-f (y+1)) = f (a+i)-f (a+(i+1:ℕ)) := by
    rw [show Ico (a+(i:ℤ)) (a+i+1) = {a+(i:ℤ)} from by ext y; simp only [mem_Ico,mem_singleton]; omega,sum_singleton]
    push_cast
    rw [add_assoc]
  simp only [e]
  rw [sum_range_sub' fun i : ℕ => f (a+i)]
  simp

variable {η : Bond d} {β : ℝ} {ψ : One d} {w w' m₁ : ℕ} {ι : Type} [Fintype ι] {D : ι → One d} {c : ι × ι → ℝ} {Z : Obs d w} {U : Obs d w'}

/-- The ordered pairs whose first charge is in a given set and whose distance is cut off by a function `f`. -/
def truncated (D : ι → One d) (c : ι × ι → ℝ) (Z : Obs d w) (n : ℕ) (f : ℤ → ℂ) (s : Finset ℤ) : Obs d (n+1) :=
  ∑ x ∈ s, mixed (fun p => (c p:ℂ)) (placeAt Z n) (positive f) (fun p => spinAt (D p.1) n) (fun p => spinAt (D p.2) n) x

/-- A current times the charge on its right with the weight `g` for the distance. -/
def rightSum (η : Bond d) (q p : One d) (n : ℕ) (g : ℤ → ℂ) (a : ℤ) (M : ℕ) : Obs d (n+1) := ∑ x ∈ Ico a (a+M), ∑ y ∈ Ico (-1) ((n:ℤ)+2), g (1*(y-x)-1)•(placeAt (η.jcur2 q) n x*spinAt p n y)

/-- A current times the charge on its left with the weight `g` for the distance. -/
def leftSum (η : Bond d) (q p : One d) (n : ℕ) (g : ℤ → ℂ) (a : ℤ) (M N : ℕ) : Obs d (n+1) := ∑ x ∈ Ico a (a+N), ∑ y ∈ Ico a (a+M), g (-1*(y-x)-0)•(placeAt (η.jcur2 q) n x*spinAt p n y)

/-- The flux of the truncated pairs through an end of the block. -/
def endFlux (η : Bond d) (D : ι → One d) (c : ι × ι → ℝ) (U : Obs d w') (n : ℕ) (f : ℤ → ℂ) (x : ℤ) : Obs d (n+1) :=
  mixed (fun p => (c p:ℂ)) (fun x => placeAt U n (x-1)) (positive f) (fun p x => placeAt (η.jcur2 (D p.1)) n (x-1)) (fun p => spinAt (D p.2) n) x

/-- The derivative of the truncated pairs. -/
theorem truncated_flow (h : Charges η β ψ D) (hZ : Conserved η D c Z U m₁) {R M N : ℕ} {f : ℤ → ℂ} (hf : Taper R f) (hR : 3 < R) {a : ℤ} (ha₀ : 0 ≤ a) (ha : m₁ ≤ a) (hn : a+M+m₁ ≤ n) (hN : M+2*R ≤ N) (hn' : a+N ≤ n) :
    dot (η.HZ 0 (n+1)) (truncated D c Z n f (Ico a (a+M))) = endFlux η D c U n f a-endFlux η D c U n f (a+M)+
      ∑ p, (c p:ℂ)•(rightSum η (D p.1) (D p.2) n (drop f) a M-leftSum η (D p.2) (D p.1) n (drop f) a M N) := by
  have hP := h.pairing hZ n
  have hm (x : ℤ) (hx : x ∈ Ico a (a+M)) := mixed_flow hP (hf.one 0 (by simp)) (hf.one 1 (by rw [abs_one]; omega)) (x:=x) (by have := (mem_Ico.mp hx).1; omega) (by have := (mem_Ico.mp hx).2; omega)
  rw [truncated,map_sum,sum_congr rfl hm,sum_add_distrib]
  refine congrArg₂ (·+·) (sum_telescope (endFlux η D c U n f) a M) ?_
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← smul_sum,sum_sub_distrib]
  refine congrArg _ (congrArg₂ (·-·) ?_ ?_)
  · refine sum_congr rfl fun x _ => ?_
    have hb : box n = Ico (-1) ((n:ℤ)+2) := by
      ext y
      simp only [box,mem_Icc,mem_Ico]
      omega
    rw [row,hb]
    refine sum_congr rfl fun y _ => ?_
    rw [one_mul]
  · rw [leftSum,sum_comm]
    refine sum_congr rfl fun x hx => ?_
    have hx' := mem_Ico.mp hx
    have hsub : Ico a (a+N) ⊆ box n := fun y hy => by
      have := mem_Ico.mp hy
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    rw [row,← sum_subset hsub fun y _ hy => ?_]
    · refine sum_congr rfl fun y _ => ?_
      rw [show -1*(x-y)-0 = y-x by ring]
      by_cases hw : drop f (y-x) = 0
      · rw [hw,zero_smul,zero_smul]
      · have hs := hf.drop_support hw
        have hc : Commute (spinAt (D p.1) n x) (placeAt (η.jcur2 (D p.2)) n y) := (spinAt_near _ n 0 x).commute_far (placeAt_near _ n y) (by
          have h₁ : (4:ℤ) ≤ |x-y| := by
            rw [abs_sub_comm]
            exact le_trans (by omega) (le_abs_self _)
          have h₂ : (4:ℝ) ≤ |(x:ℝ)-y| := by exact_mod_cast h₁
          push_cast
          linarith)
        rw [hc.eq]
    · have : drop f (y-x) = 0 := by
        by_contra hw
        have hs := hf.drop_support hw
        exact hy (mem_Ico.mpr ⟨by omega,by omega⟩)
      rw [this,zero_smul]

/-- A spacing that grows more slowly than every power of the length of a block. -/
theorem spacing_bounds {κ : ℝ} (hκ : 0 < κ) (l k : ℕ) : ∀ᶠ h : ℕ in atTop, 8*l < spacing h ∧ (spacing h:ℝ)^2 ≤ √(h:ℝ) ∧ ((h:ℝ)^k+3)^2*Real.exp (-(κ*((spacing h:ℝ)/4-2*l))) ≤ 1 := by
  filter_upwards [spacing_large.eventually_gt_atTop (8*l),(spacing_small 4).eventually_le_const one_pos,(spacing_tail hκ l k).eventually_le_const one_pos,eventually_gt_atTop 0] with h h₁ h₂ h₃ h₄
  have hh : (0:ℝ) < h := by exact_mod_cast h₄
  refine ⟨h₁,Real.le_sqrt_of_sq_le ?_,le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) h₃⟩
  · rw [div_le_one hh] at h₂
    rwa [← pow_mul]
  · exact pow_le_pow_right₀ (by linarith [show (0:ℝ) ≤ (h:ℝ)^k by positivity]) (by norm_num)

/-- Approximate primitives of the products of a current with the charge at the distance of the cutoff give a vector that moves slowly. The numbers `E₁` and `E₂` bound the error and the size of the primitives,
and `E₃` bounds their correlations with local operators. -/
theorem Conserved.assemble (hZ : Conserved η D c Z U m₁) (h : Charges η β ψ D) : ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, ∀ᶠ h : ℕ in atTop, ∀ (n m K : ℕ) (f : ℤ → ℂ) (a : ℤ), Taper (m*h) f → n ≤ h^k → 0 < m → h+m₁ ≤ a → a+(K+2*m)*h+2*h+m₁ ≤ n → ∀ E₁ E₂ E₃ : ℝ, 0 ≤ E₁ → 0 ≤ E₂ → 0 ≤ E₃ →
    (∀ p : ι × ι, ∃ V : Obs d (n+1), deviation (fieldEnergy η β ψ n) 1 (dot (η.HZ 0 (n+1)) V-rightSum η (D p.1) (D p.2) n (drop f) a (K*h)) ≤ E₁ ∧ deviation (fieldEnergy η β ψ n) 1 V ≤ E₂ ∧
      ∀ (x : ℤ) (X : Obs d (n+1)), Near (w+w'+3:ℕ) x X → ‖X‖ ≤ 1 → ‖gibbs (fieldEnergy η β ψ n) 1 (X*V)‖ ≤ E₃) →
    (∀ p : ι × ι, ∃ V : Obs d (n+1), deviation (fieldEnergy η β ψ n) 1 (dot (η.HZ 0 (n+1)) V-leftSum η (D p.2) (D p.1) n (drop f) a (K*h) ((K+2*m)*h)) ≤ E₁ ∧ deviation (fieldEnergy η β ψ n) 1 V ≤ E₂ ∧
      ∀ (x : ℤ) (X : Obs d (n+1)), Near (w+w'+3:ℕ) x X → ‖X‖ ≤ 1 → ‖gibbs (fieldEnergy η β ψ n) 1 (X*V)‖ ≤ E₃) → ∃ Y : Obs d (n+1),
      deviation (fieldEnergy η β ψ n) 1 (dot (η.HZ 0 (n+1)) Y) ≤ B*√(m*h)+B*E₁ ∧ deviation (fieldEnergy η β ψ n) 1 Y ≤ B*√(K*h*(m*h))+B*E₂ ∧
      ∀ (x : ℤ) (X : Obs d (n+1)), Near (w+w'+3:ℕ) x X → ‖gibbs (fieldEnergy η β ψ n) 1 (X*(Y-truncated D c Z n f (Ico a (a+(K*h:ℕ)))))‖ ≤ B*E₃*‖X‖ := by
  obtain ⟨C,κ,hC,hκ,hr⟩ := rates_exist η β h.field
  let l := w+w'+3
  let b := scaleOf η D c Z U
  obtain ⟨hb,hb₁,hb₂,hb₃,hb₄⟩ := scaleOf_bounds η D c Z U
  have hb₀ : 0 < b := by linarith
  let g : ℝ := Fintype.card (ι × ι)*b
  have hg : 0 ≤ g := by positivity
  let C' := 28*(1+Fintype.card (ι × ι))*C*(l+1)^2*b^3
  have hC' : 0 < C' := by positivity
  refine ⟨4*C'+2*g,by positivity,fun k => ?_⟩
  filter_upwards [spacing_bounds hκ l k,eventually_ge_atTop 4] with h₀ hL hh₀ n m K f a hf hn hm₀ ha hn' E₁ E₂ E₃ hE₁ hE₂ hE₃ hV₁ hV₂
  obtain ⟨hL₁,hL₂,hL₃⟩ := hL
  have hH := h.field.exponent β n
  have hh : (0:ℝ) < h₀ := by exact_mod_cast (by omega : 0 < h₀)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm₀
  have ha₀ : 0 ≤ a := by omega
  have hz₁ : (0:ℤ) ≤ h₀ := Int.natCast_nonneg h₀
  have hz₂ : (0:ℤ) ≤ m₁ := Int.natCast_nonneg m₁
  have hKh : 0 ≤ (K:ℤ)*h₀ := by positivity
  have hmh : 0 ≤ (m:ℤ)*h₀ := by positivity
  have hP := h.pairing hZ n
  have hR : 3 < m*h₀ := by
    calc 3 < 1*h₀ := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ hm₀
  have hs' : (n+3)^2*Real.exp (-(κ*((spacing h₀:ℝ)/4-2*l))) ≤ 1 := by
    refine le_trans ?_ hL₃
    have : (n:ℝ) ≤ (h₀:ℝ)^k := by exact_mod_cast hn
    gcongr
  have hroot : (spacing h₀:ℝ)^2 ≤ √(m*h₀) := hL₂.trans (Real.sqrt_le_sqrt (le_mul_of_one_le_left hh.le hm'))
  choose V₁ i₁ i₂ i₃ using hV₁
  choose V₂ j₁ j₂ j₃ using hV₂
  let S := ∑ p, (c p:ℂ)•(V₁ p-V₂ p)
  let P := truncated D c Z n f (Ico a (a+(K*h₀:ℕ)))
  let e₂ := √(K*h₀*(m*h₀))
  have hcp (p : ι × ι) : ‖(c p:ℂ)‖ ≤ b := hP.coefficient p
  have total (f : ι × ι → Obs d (n+1)) {q : ℝ} (hf : ∀ p, deviation (fieldEnergy η β ψ n) 1 (f p) ≤ q) : deviation (fieldEnergy η β ψ n) 1 (∑ p, (c p:ℂ)•f p) ≤ g*q := by
    refine (dev_sum hH _ _).trans ((sum_le_sum (g:=fun _ => b*q) fun p _ => ?_).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul]; ring))
    rw [dev_smul hH]
    exact mul_le_mul (hcp p) (hf p) (dev_nonneg _ _ _) hb₀.le
  have hcut (r : ℤ) (hr : positive f r ≠ 0) : 1 ≤ r ∧ r ≤ 2*(m*h₀:ℕ) := by
    have := hf.positive_support hr
    omega
  have hbox : Ico a (a+(K*h₀:ℕ)) ⊆ box n := fun y hy => by
    have := mem_Ico.mp hy
    push_cast at this
    exact mem_Icc.mpr ⟨by linarith,by linarith⟩
  have hflux (x : ℤ) (hx : -1 ≤ x ∧ x ≤ n+1) : deviation (fieldEnergy η β ψ n) 1 (endFlux η D c U n f x) ≤ C'*(2*√(m*h₀)) := by
    have := mixed_sum (hr n) (fun p : ι × ι => hP.shifted p.1) (fun p => hP.spin p.2) hb hcp (fun x => (hP.contact x).1) (fun x => (hP.contact x).2) hL₁ hs' hf.positive_norm hcut (s:={x})
      (singleton_subset_iff.mpr (mem_Icc.mpr hx))
    rw [sum_singleton,card_singleton] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hC'.le)
    push_cast
    rw [Real.sqrt_one,mul_one,one_mul]
    linarith
  have hsize : deviation (fieldEnergy η β ψ n) 1 P ≤ C'*(2*e₂) := by
    have := mixed_sum (hr n) (fun p : ι × ι => hP.spin p.1) (fun p => hP.spin p.2) hb hcp (fun x => (hP.correction x).1) (fun x => (hP.correction x).2) hL₁ hs' hf.positive_norm hcut hbox
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hC'.le)
    have hcard : (((Ico a (a+(K*h₀:ℕ))).card:ℕ):ℝ) = K*h₀ := by
      rw [Int.card_Ico,add_sub_cancel_left,Int.toNat_natCast]
      push_cast
      rfl
    rw [hcard]
    push_cast
    have : (spacing h₀:ℝ)^2*√(K*h₀) ≤ e₂ := by
      calc _ ≤ √(m*h₀)*√(K*h₀) := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)
        _ = _ := by rw [← Real.sqrt_mul (by positivity)]; simp only [e₂]; congr 1; ring
    linarith
  have he₂₀ : 0 ≤ e₂ := Real.sqrt_nonneg _
  refine ⟨P-S,?_,?_,fun x X hX => ?_⟩
  · have hflow := truncated_flow (n:=n) h hZ (R:=m*h₀) (M:=K*h₀) (N:=(K+2*m)*h₀) hf hR (a:=a) ha₀ (by omega) (by push_cast; linarith) (by rw [add_mul,mul_assoc]) (by push_cast; linarith)
    have e : dot (η.HZ 0 (n+1)) (P-S) = endFlux η D c U n f a-endFlux η D c U n f (a+(K*h₀:ℕ))-
        ∑ p, (c p:ℂ)•((dot (η.HZ 0 (n+1)) (V₁ p)-rightSum η (D p.1) (D p.2) n (drop f) a (K*h₀))-(dot (η.HZ 0 (n+1)) (V₂ p)-leftSum η (D p.2) (D p.1) n (drop f) a (K*h₀) ((K+2*m)*h₀))) := by
      simp only [S]
      rw [map_sub,hflow,map_sum,add_sub_assoc,← sum_sub_distrib,sub_eq_add_neg _ (∑ p, _),← sum_neg_distrib]
      refine congrArg _ (sum_congr rfl fun p _ => ?_)
      rw [map_smul,map_sub,← smul_sub,← smul_neg]
      congr 1
      abel
    rw [e]
    refine (dev_sub hH _ _).trans ((add_le_add ((dev_sub hH _ _).trans (add_le_add (hflux _ ⟨by linarith,by linarith⟩) (hflux _ ⟨by push_cast; linarith,by push_cast; linarith⟩)))
      (total _ (q:=E₁+E₁) fun p => (dev_sub hH _ _).trans (add_le_add (i₁ p) (j₁ p)))).trans ?_)
    have h₅ : 0 ≤ √((m:ℝ)*h₀) := Real.sqrt_nonneg _
    linarith [show 0 ≤ g*√((m:ℝ)*h₀) by positivity,show 0 ≤ C'*E₁ by positivity]
  · refine (dev_sub hH _ _).trans ((add_le_add hsize (total _ (q:=E₂+E₂) fun p => (dev_sub hH _ _).trans (add_le_add (i₂ p) (j₂ p)))).trans ?_)
    linarith [show 0 ≤ C'*e₂ by positivity,show 0 ≤ g*e₂ by positivity,show 0 ≤ C'*E₂ by positivity]
  · have hone (V : Obs d (n+1)) (hV : ∀ (x : ℤ) (X : Obs d (n+1)), Near l x X → ‖X‖ ≤ 1 → ‖gibbs (fieldEnergy η β ψ n) 1 (X*V)‖ ≤ E₃) : ‖gibbs (fieldEnergy η β ψ n) 1 (X*V)‖ ≤ E₃*‖X‖ := by
      by_cases h₀ : ‖X‖ = 0
      · rw [norm_eq_zero.mp h₀,zero_mul]
        simp [gibbs]
      · have hX₀ : 0 < ‖X‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h₀)
        have k₁ := hV x (((‖X‖⁻¹:ℝ):ℂ)•X) (hX.smul _) (by rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ h₀])
        rw [smul_mul_assoc,gibbs_smul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hX₀] at k₁
        linarith
    rw [show P-S-truncated D c Z n f (Ico a (a+(K*h₀:ℕ))) = -S by simp only [P]; abel,Matrix.mul_neg,gibbs_neg,norm_neg]
    simp only [S]
    rw [mul_sum,gibbs_sum]
    refine (norm_sum_le_of_le (n:=fun _ => b*(2*(E₃*‖X‖))) _ fun p _ => ?_).trans ?_
    · rw [mul_smul_comm,gibbs_smul,norm_mul,mul_sub,gibbs_sub]
      exact mul_le_mul (hcp p) ((norm_sub_le _ _).trans (by linarith [hone _ (i₃ p),hone _ (j₃ p)])) (norm_nonneg _) hb₀.le
    · rw [sum_const,card_univ,nsmul_eq_mul]
      have h₅ : 0 ≤ E₃*‖X‖ := by positivity
      calc _ = 2*g*(E₃*‖X‖) := by simp only [g]; ring
        _ ≤ (4*C'+2*g)*(E₃*‖X‖) := mul_le_mul_of_nonneg_right (by linarith) h₅
        _ = _ := by ring

theorem right_exchange (η : Bond d) (q p : One d) (n : ℕ) {R : ℕ} (hR : 0 < R) (h K : ℕ) (a : ℤ) :
    ∑ x ∈ Ico a (a+K*h), ∑ y ∈ Ico (-1) ((n:ℤ)+2), weight R (1*(y-x)-1)•(placeAt (η.jcur2 q) n x*spinAt p n y) = rightSum η q p n (drop (cutoff R R)) a (K*h) := by
  rw [rightSum,Nat.cast_mul]
  simp only [drop_weight hR]

theorem left_exchange (η : Bond d) (q p : One d) (n : ℕ) {R : ℕ} (hR : 0 < R) (h K M : ℕ) (a : ℤ) :
    ∑ x ∈ Ico a (a+(M:ℕ)*h), ∑ y ∈ Ico a (a+(K*h:ℕ)), weight R (-1*(y-x)-0)•(placeAt (η.jcur2 q) n x*spinAt p n y) = leftSum η q p n (drop (cutoff R R)) a (K*h) (M*h) := by
  rw [leftSum,Nat.cast_mul M]
  simp only [drop_weight hR]

/-- The vector that moves slowly. Its size and its derivative are measured by the length `K*h` of the block and by the cutoff `m*h`. It has the same correlations with local operators as the truncated
pairs. -/
theorem Conserved.test (hZ : Conserved η D c Z U m₁) (h : Charges η β ψ D) (hs : ∀ i, Smooth η β ψ (D i)) : ∃ B : ℝ, 0 < B ∧ ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ h : ℕ in atTop,
    ∀ (n K : ℕ) (a : ℤ), n ≤ h^k → 2*m ≤ K → h+m₁ ≤ a → a+(K+2*m)*h+2*h+m₁ ≤ n → ∃ Y : Obs d (n+1),
      deviation (fieldEnergy η β ψ n) 1 (dot (η.HZ 0 (n+1)) Y) ≤ B*√(m*h)+ε*√((K:ℝ)/m) ∧ deviation (fieldEnergy η β ψ n) 1 Y ≤ B*√(K*h*(m*h)) ∧
      ∀ (x : ℤ) (X : Obs d (n+1)), Near (w+w'+3:ℕ) x X → ‖gibbs (fieldEnergy η β ψ n) 1 (X*(Y-truncated D c Z n (cutoff (m*h) (m*h)) (Ico a (a+(K*h:ℕ)))))‖ ≤ ε*‖X‖ := by
  obtain ⟨B,hB,hY⟩ := hZ.assemble h
  let b := scaleOf η D c Z U
  obtain ⟨hb,hb₁,-⟩ := scaleOf_bounds η D c Z U
  have hb₀ : 0 < b := by linarith
  refine ⟨2*B,by positivity,fun k ε hε => ?_⟩
  let ε₁ := min (ε/(2*B)) (1/2)
  have hε₁ : 0 < ε₁ := by positivity
  have hε₂ : B*(2*ε₁) ≤ ε := by
    have : ε₁ ≤ ε/(2*B) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hε₃ : 2*ε₁ ≤ 1 := by linarith [show ε₁ ≤ 1/2 from min_le_right _ _]
  have hex (p : ι × ι) := (hs p.1).exchange h.field (h.conserved p.1) (h.conserved p.2) (fun n => (spin_field h (w+w'+3) n p.2 (hb₁ p.2).1).mean) (by omega : 3 ≤ w+w'+3) hb₀ (hb₁ p.1).2 (hb₁ p.2).1 (hb₁ p.2).2 k hε₁
  choose M₀ hM₀ using hex
  refine ⟨univ.sup M₀+1,fun m hm => ?_⟩
  have hm₁ (p : ι × ι) : M₀ p ≤ m := (le_sup (f:=M₀) (mem_univ p)).trans (by omega)
  have hm₀ : 0 < m := by omega
  filter_upwards [eventually_all.mpr fun p => hM₀ p m (hm₁ p),hY k,eventually_ge_atTop 1] with h₀ he hY hh₀ n K a hn hK ha hn'
  have hh : (0:ℝ) < h₀ := by exact_mod_cast hh₀
  have hm' : (0:ℝ) < m := by exact_mod_cast hm₀
  have hR₀ : 0 < m*h₀ := Nat.mul_pos hm₀ hh₀
  have hK' : 2*(m:ℝ) ≤ K := by exact_mod_cast hK
  have hmh : 0 ≤ (m:ℤ)*h₀ := by positivity
  have hz₂ : (0:ℤ) ≤ m₁ := Int.natCast_nonneg m₁
  have hz₁ : (0:ℤ) ≤ h₀ := Int.natCast_nonneg h₀
  let e₁ := √((K:ℝ)/m)
  let e₂ := √(K*h₀*(m*h₀))
  have he₁₀ : 0 ≤ e₁ := Real.sqrt_nonneg _
  have he₂₀ : 0 ≤ e₂ := Real.sqrt_nonneg _
  have he₁ : √(((K+2*m:ℕ):ℝ)/m) ≤ 2*e₁ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity),mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    push_cast
    linarith
  have he₂ : √(((K+2*m:ℕ):ℝ)*h₀*(m*h₀)) ≤ 2*e₂ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    push_cast
    have : (0:ℝ) ≤ h₀*(m*h₀) := by positivity
    nlinarith
  obtain ⟨Y,y₁,y₂,y₃⟩ := hY n m K _ a (taper_cutoff hR₀) hn hm₀ ha hn' (ε₁*(2*e₁)) (ε₁*(2*e₂)) ε₁ (by positivity) (by positivity) hε₁.le
    (fun p => by
      obtain ⟨V,i₁,i₂,i₃⟩ := he p n K a (-1) (n+2) 1 1 hn (.inl rfl) (by norm_num) (by norm_num) (by linarith) (by linarith) le_rfl le_rfl
      rw [right_exchange _ _ _ _ hR₀] at i₁
      exact ⟨V,i₁.trans (mul_le_mul_of_nonneg_left (by linarith) hε₁.le),i₂.trans (mul_le_mul_of_nonneg_left (by linarith) hε₁.le),fun x X hX hX₁ => i₃ x X hX (hX₁.trans hb)⟩)
    (fun p => by
      obtain ⟨V,j₁,j₂,j₃⟩ := he p.swap n (K+2*m) a a (a+(K*h₀:ℕ)) (-1) 0 hn (.inr rfl) (by norm_num) (by norm_num) (by linarith) (by push_cast; linarith) (by linarith) (by push_cast; linarith)
      rw [left_exchange _ _ _ _ hR₀] at j₁
      exact ⟨V,j₁.trans (mul_le_mul_of_nonneg_left he₁ hε₁.le),j₂.trans (mul_le_mul_of_nonneg_left he₂ hε₁.le),fun x X hX hX₁ => j₃ x X hX (hX₁.trans hb)⟩)
  refine ⟨Y,y₁.trans ?_,y₂.trans ?_,fun x X hX => (y₃ x X hX).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  · have : B*(ε₁*(2*e₁)) ≤ ε*e₁ := by
      calc _ = B*(2*ε₁)*e₁ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hε₂ he₁₀
    linarith [show 0 ≤ B*√((m:ℝ)*h₀) by positivity]
  · have : B*(ε₁*(2*e₂)) ≤ B*e₂ := by
      calc _ = B*((2*ε₁)*e₂) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left he₂₀ hε₃) hB.le
    linarith
  · linarith [show 0 < B*ε₁ by positivity]

end Kpz.ThermalOrder
