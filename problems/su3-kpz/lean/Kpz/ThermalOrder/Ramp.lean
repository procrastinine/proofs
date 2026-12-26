import Kpz.ThermalOrder.Nearby
import Kpz.ThermalOrder.Hats

/-!
# Weights with slowly varying edges

The indicator function of a block is averaged over two shifts. The difference between a current with the averaged weights and the total current on the block, the change of the current by a further average, and the
current with the gradient of the weights are averages of total currents on short blocks at the edges.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.ThermalState Kpz.ThermalTransport
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ} [NeZero d] {H₀ H : Obs d (n+1)} {β A A' e e' N N' : ℝ} {P : Fin (n+1) → Prop} {Y Y' : Obs d (n+1)}

/-- An operator that is close to the time derivative of an operator supported outside the set `P`. -/
def Prim (H₀ H : Obs d (n+1)) (β : ℝ) (P : Fin (n+1) → Prop) (A e N : ℝ) (Y : Obs d (n+1)) : Prop :=
  ∃ W : Obs d (n+1), deviation H β W ≤ A ∧ deviation H β (dot H₀ W-Y) ≤ e ∧ ‖W‖ ≤ N ∧ Avoid P W

namespace Prim

theorem mono (h : Prim H₀ H β P A e N Y) (hA : A ≤ A') (he : e ≤ e') (hN : N ≤ N') : Prim H₀ H β P A' e' N' Y := by
  obtain ⟨W,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨W,h₁.trans hA,h₂.trans he,h₃.trans hN,h₄⟩

theorem zero (hH : Hᴴ = H) : Prim H₀ H β P 0 0 0 (0 : Obs d (n+1)) := ⟨0,(dev_zero hH).le,by rw [map_zero,sub_zero,dev_zero hH],norm_zero.le,Avoid.zero⟩

theorem add (hH : Hᴴ = H) (h : Prim H₀ H β P A e N Y) (h' : Prim H₀ H β P A' e' N' Y') : Prim H₀ H β P (A+A') (e+e') (N+N') (Y+Y') := by
  obtain ⟨W,h₁,h₂,h₃,h₄⟩ := h
  obtain ⟨V,k₁,k₂,k₃,k₄⟩ := h'
  refine ⟨W+V,(deviation_sum _ _ _ _ hH).trans (add_le_add h₁ k₁),?_,(norm_add_le _ _).trans (add_le_add h₃ k₃),h₄.add k₄⟩
  rw [map_add,show dot H₀ W+dot H₀ V-(Y+Y') = (dot H₀ W-Y)+(dot H₀ V-Y') by abel]
  exact (deviation_sum _ _ _ _ hH).trans (add_le_add h₂ k₂)

theorem smul (hH : Hᴴ = H) (h : Prim H₀ H β P A e N Y) (z : ℂ) : Prim H₀ H β P (‖z‖*A) (‖z‖*e) (‖z‖*N) (z•Y) := by
  obtain ⟨W,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨z•W,?_,?_,?_,h₄.smul z⟩
  · rw [dev_smul hH]
    exact mul_le_mul_of_nonneg_left h₁ (norm_nonneg z)
  · rw [map_smul,← smul_sub,dev_smul hH]
    exact mul_le_mul_of_nonneg_left h₂ (norm_nonneg z)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left h₃ (norm_nonneg z)

theorem sub (hH : Hᴴ = H) (h : Prim H₀ H β P A e N Y) (h' : Prim H₀ H β P A' e' N' Y') : Prim H₀ H β P (A+A') (e+e') (N+N') (Y-Y') := by
  have := h.add hH (h'.smul hH (-1))
  rw [norm_neg,norm_one,one_mul,one_mul,one_mul,neg_one_smul,← sub_eq_add_neg] at this
  exact this

theorem nonneg (h : Prim H₀ H β P A e N Y) : 0 ≤ A ∧ 0 ≤ e ∧ 0 ≤ N := by
  obtain ⟨W,h₁,h₂,h₃,-⟩ := h
  exact ⟨(dev_nonneg _ _ _).trans h₁,(dev_nonneg _ _ _).trans h₂,(norm_nonneg _).trans h₃⟩

/-- A sum with coefficients. -/
theorem sum (hH : Hᴴ = H) {I : Type*} (s : Finset I) (z : I → ℂ) (Y : I → Obs d (n+1)) (h : ∀ i ∈ s, Prim H₀ H β P A e N (Y i)) {Z : ℝ} (hz : ∑ i ∈ s, ‖z i‖ ≤ Z) (hA : 0 ≤ A) (he : 0 ≤ e) (hN : 0 ≤ N) :
    Prim H₀ H β P (Z*A) (Z*e) (Z*N) (∑ i ∈ s, z i•Y i) := by
  classical
  have key : Prim H₀ H β P ((∑ i ∈ s, ‖z i‖)*A) ((∑ i ∈ s, ‖z i‖)*e) ((∑ i ∈ s, ‖z i‖)*N) (∑ i ∈ s, z i•Y i) := by
    clear hz
    induction s using Finset.induction_on with
    | empty => simpa using zero hH
    | insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi,add_mul,add_mul,add_mul]
      exact ((h i (mem_insert_self _ _)).smul hH (z i)).add hH (ih fun k hk => h k (mem_insert_of_mem hk))
  exact key.mono (mul_le_mul_of_nonneg_right hz hA) (mul_le_mul_of_nonneg_right hz he) (mul_le_mul_of_nonneg_right hz hN)

end Prim

/-- The coefficients of the average over two shifts. -/
def shift (w : ℕ) : ℂ := ((w:ℂ)^2)⁻¹

theorem shift_norm (w : ℕ) : ‖shift w‖ = ((w:ℝ)^2)⁻¹ := by rw [shift,norm_inv,norm_pow,Complex.norm_natCast]

theorem shift_total {w : ℕ} (hw : 0 < w) : ∑ _t ∈ range w ×ˢ range w, ‖shift w‖ = 1 := by
  have : (w:ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  rw [sum_const,card_product,card_range,nsmul_eq_mul,shift_norm]
  push_cast
  field_simp

/-- The indicator function of a block with averaged edges. -/
def ramp (a : ℤ) (h w : ℕ) (x : ℤ) : ℂ := ∑ t ∈ range w ×ˢ range w, shift w*if a+(t.1+t.2) ≤ x ∧ x < a+(t.1+t.2)+h then 1 else 0

/-- The gradient at one of the edges. -/
def tent (w : ℕ) (r : ℤ) : ℂ := ∑ t ∈ range w ×ˢ range w, shift w*if r = t.1+t.2 then 1 else 0

variable {a : ℤ} {h w : ℕ}

theorem ramp_support {x : ℤ} (hx : ramp a h w x ≠ 0) : a ≤ x ∧ x+1 ≤ a+h+2*w := by
  obtain ⟨t,ht,hne⟩ := exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨h₁,h₂⟩ := mem_product.mp ht
  have h₁ := mem_range.mp h₁
  have h₂ := mem_range.mp h₂
  have h₃ : a+(t.1+t.2) ≤ x ∧ x < a+(t.1+t.2)+h := by
    by_contra hc
    exact hne (by rw [ite_eq_right hc,mul_zero])
  omega

theorem ramp_norm (hw : 0 < w) (x : ℤ) : ‖ramp a h w x‖ ≤ 1 := by
  rw [← shift_total hw]
  refine norm_sum_le_of_le _ fun t _ => ?_
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  split <;> simp

theorem ramp_gradient (x : ℤ) : ramp a h w x-ramp a h w (x-1) = tent w (x-a)-tent w (x-a-h) := by
  unfold ramp tent
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_sub,← mul_sub]
  congr 1
  split <;> split <;> split <;> split <;> first | omega | simp

theorem tent_support {r : ℤ} (hr : tent w r ≠ 0) : 0 ≤ r ∧ r+1 ≤ 2*w := by
  obtain ⟨t,ht,hne⟩ := exists_ne_zero_of_sum_ne_zero hr
  obtain ⟨h₁,h₂⟩ := mem_product.mp ht
  have h₁ := mem_range.mp h₁
  have h₂ := mem_range.mp h₂
  have h₃ : r = t.1+t.2 := by
    by_contra hc
    exact hne (by rw [ite_eq_right hc,mul_zero])
  omega

/-- The indicator function of the integers between `0` and `w`. -/
def slab (w : ℕ) (r : ℤ) : ℂ := if 0 ≤ r ∧ r < w then 1 else 0

theorem slab_norm (w : ℕ) (r : ℤ) : ‖slab w r‖ ≤ 1 := by
  unfold slab
  split <;> simp

theorem tent_eq (w : ℕ) (r : ℤ) : tent w r = ∑ t ∈ range w, shift w*slab w (r-t) := by
  unfold tent
  rw [sum_product]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_sum]
  congr 1
  unfold slab
  by_cases h : 0 ≤ r-t ∧ r-t < w
  · rw [ite_eq_left h,sum_eq_single (r-t).toNat (fun s _ hs => ite_eq_right (by simp only; omega)) fun hs => (hs (mem_range.mpr (by omega))).elim,ite_eq_left (by simp only; omega)]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun s hs => ite_eq_right ?_
    have := mem_range.mp hs
    simp only
    omega

/-- The tent function is a real number between `0` and `1/w`. -/
theorem tent_real (hw : 0 < w) (r : ℤ) : ∃ x : ℝ, tent w r = x ∧ 0 ≤ x ∧ x ≤ (w:ℝ)⁻¹ := by
  have hw' : (w:ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  let g : ℕ → ℝ := fun t => if 0 ≤ r-t ∧ r-t < w then 1 else 0
  have hg (t : ℕ) : 0 ≤ g t ∧ g t ≤ 1 := by
    simp only [g]
    split <;> norm_num
  refine ⟨((w:ℝ)^2)⁻¹*∑ t ∈ range w, g t,?_,mul_nonneg (by positivity) (sum_nonneg fun t _ => (hg t).1),?_⟩
  · rw [tent_eq,← mul_sum,shift]
    push_cast
    congr 1
    refine sum_congr rfl fun t _ => ?_
    simp only [slab,g]
    split <;> simp
  · calc _ ≤ ((w:ℝ)^2)⁻¹*∑ _t ∈ range w, (1:ℝ) := mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => (hg t).2) (by positivity)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; field_simp

theorem gradient_norm (hw : 0 < w) (x : ℤ) : ‖ramp a h w x-ramp a h w (x-1)‖ ≤ (w:ℝ)⁻¹ := by
  obtain ⟨u,hu,hu₀,hu₁⟩ := tent_real hw (x-a)
  obtain ⟨v,hv,hv₀,hv₁⟩ := tent_real hw (x-a-h)
  rw [ramp_gradient,hu,hv,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem tent_step (hw : 0 < w) (r : ℤ) : ‖tent w (r+1)-tent w r‖ ≤ ((w:ℝ)^2)⁻¹ := by
  have h₁ : tent w (r+1)-tent w r = shift w*(slab w (r+1)-slab w (r+1-w)) := by
    rw [tent_eq,tent_eq,← mul_sum,← mul_sum,← mul_sub,← sum_sub_distrib]
    congr 1
    have h₂ := sum_range_sub' (fun t : ℕ => slab w (r+1-t)) w
    simp only [Nat.cast_zero,sub_zero] at h₂
    rw [← h₂]
    refine sum_congr rfl fun t _ => ?_
    congr 2
    push_cast
    ring
  rw [h₁,norm_mul,shift_norm]
  refine mul_le_of_le_one_right (by positivity) ?_
  unfold slab
  split <;> split <;> first | omega | simp

theorem gradient_step (hw : 0 < w) (x : ℤ) : ‖(ramp a h w (x+1)-ramp a h w (x+1-1))-(ramp a h w x-ramp a h w (x-1))‖ ≤ 2*((w:ℝ)^2)⁻¹ := by
  rw [ramp_gradient,ramp_gradient]
  have h₁ := tent_step hw (x-a)
  have h₂ := tent_step hw (x-a-h)
  rw [show x+1-a = x-a+1 by ring,show x-a+1-h = x-a-h+1 by ring]
  calc _ = ‖(tent w (x-a+1)-tent w (x-a))-(tent w (x-a-h+1)-tent w (x-a-h))‖ := by congr 1; ring
    _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem gradient_support {x : ℤ} (hx : ramp a h w x-ramp a h w (x-1) ≠ 0) : (a ≤ x ∧ x < a+2*w) ∨ (a+h ≤ x ∧ x < a+h+2*w) := by
  rw [ramp_gradient] at hx
  by_cases h₀ : tent w (x-a) = 0
  · rw [h₀,zero_sub,neg_ne_zero] at hx
    have := tent_support hx
    omega
  · have := tent_support h₀
    omega

theorem gradient_total (hw : 0 < w) (s : Finset ℤ) : ∑ x ∈ s, ‖ramp a h w x-ramp a h w (x-1)‖^2 ≤ 4/w := by
  have hw' : (w:ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  let T := Ico a (a+2*w) ∪ Ico (a+h) (a+h+2*w)
  have hT : (T.card:ℝ) ≤ 4*w := by
    have h₁ : T.card ≤ 4*w := by
      refine (card_union_le _ _).trans ?_
      rw [Int.card_Ico,Int.card_Ico]
      omega
    exact_mod_cast h₁
  calc _ ≤ ∑ x ∈ s, if x ∈ T then ((w:ℝ)⁻¹)^2 else 0 := by
        refine sum_le_sum fun x _ => ?_
        split
        · exact pow_le_pow_left₀ (norm_nonneg _) (gradient_norm hw x) 2
        · rename_i hx
          have : ramp a h w x-ramp a h w (x-1) = 0 := by
            by_contra hc
            refine hx (mem_union.mpr ((gradient_support hc).imp (fun h => mem_Ico.mpr h) fun h => mem_Ico.mpr h))
          rw [this,norm_zero]
          norm_num
    _ = ((s.filter (· ∈ T)).card:ℝ)*((w:ℝ)⁻¹)^2 := by rw [← sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ (4*w)*((w:ℝ)⁻¹)^2 := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hT) (by positivity)
        exact_mod_cast card_le_card fun x hx => (mem_filter.mp hx).2
    _ = _ := by field_simp

theorem ramp_total (hw : 0 < w) (s : Finset ℤ) : ∑ x ∈ s, ‖ramp a h w x‖^2 ≤ h+2*w := by
  calc _ ≤ ∑ x ∈ s, if x ∈ Ico a (a+h+2*w) then (1:ℝ) else 0 := by
        refine sum_le_sum fun x _ => ?_
        split
        · exact pow_le_one₀ (norm_nonneg _) (ramp_norm hw x)
        · rename_i hx
          have : ramp a h w x = 0 := by
            by_contra hc
            have := ramp_support hc
            exact hx (mem_Ico.mpr ⟨this.1,by omega⟩)
          rw [this,norm_zero]
          norm_num
    _ = ((s.filter (· ∈ Ico a (a+h+2*w))).card:ℝ) := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    _ ≤ ((Ico a (a+h+2*w)).card:ℝ) := by exact_mod_cast card_le_card fun x hx => (mem_filter.mp hx).2
    _ = _ := by
        rw [Int.card_Ico,show a+h+2*w-a = ((h+2*w:ℕ):ℤ) by push_cast; ring,Int.toNat_natCast]
        push_cast
        rfl

/-- The total current on a block. -/
def lump (j : ℤ → Obs d (n+1)) (x : ℤ) (k : ℕ) : Obs d (n+1) := ∑ y ∈ Ico x (x+k), j y

omit [NeZero d] in
/-- Two blocks shifted by `s` differ by two blocks of length `s`. -/
theorem lump_shift (j : ℤ → Obs d (n+1)) (x : ℤ) (h s : ℕ) : lump j x h-lump j (x+s) h = lump j x s-lump j (x+h) s := by
  unfold lump
  have h₁ := sum_union (f:=j) (Ico_disjoint_Ico_consecutive x (x+h) (x+h+s))
  have h₂ := sum_union (f:=j) (Ico_disjoint_Ico_consecutive x (x+s) (x+s+h))
  rw [Ico_union_Ico_eq_Ico (by omega) (by omega)] at h₁ h₂
  rw [show x+s+h = x+h+s by ring] at h₂ ⊢
  rw [h₂] at h₁
  generalize ∑ y ∈ Ico x (x+h), j y = A at *
  generalize ∑ y ∈ Ico (x+h) (x+h+s), j y = B at *
  generalize ∑ y ∈ Ico x (x+s), j y = C at *
  generalize ∑ y ∈ Ico (x+s) (x+h+s), j y = D at *
  rw [eq_sub_iff_add_eq.mpr h₁]
  abel

omit [NeZero d] in
theorem lump_sum (j : ℤ → Obs d (n+1)) {x : ℤ} {k : ℕ} (hx : -1 ≤ x) (hx' : x+k ≤ n+2) (g : ℤ → ℂ) (hg : ∀ y, g y = if x ≤ y ∧ y < x+k then 1 else 0) : ∑ y ∈ box n, g y•j y = lump j x k := by
  rw [lump,← sum_subset (s₁:=Ico x (x+k)) (s₂:=box n) (fun y hy => by have := mem_Ico.mp hy; exact mem_Icc.mpr ⟨by omega,by omega⟩) fun y _ hy => by rw [hg,ite_eq_right (mt mem_Ico.mpr hy),zero_smul]]
  exact sum_congr rfl fun y hy => by rw [hg,ite_eq_left (mem_Ico.mp hy),one_smul]

omit [NeZero d] in
theorem ramp_lumps (j : ℤ → Obs d (n+1)) (ha : -1 ≤ a) (ha' : a+h+2*w ≤ n+2) : ∑ x ∈ box n, ramp a h w x•j x = ∑ t ∈ range w ×ˢ range w, shift w•lump j (a+(t.1+t.2:ℕ)) h := by
  unfold ramp
  simp only [sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨h₁,h₂⟩ := mem_product.mp ht
  have h₁ := mem_range.mp h₁
  have h₂ := mem_range.mp h₂
  simp only [mul_smul]
  rw [← smul_sum]
  congr 1
  exact lump_sum j (by omega) (by omega) _ fun y => by push_cast; rfl

variable {j : ℤ → Obs d (n+1)}

/-- Currents on short blocks near the edges. -/
def Short (H₀ H : Obs d (n+1)) (β : ℝ) (P : Fin (n+1) → Prop) (A e N : ℝ) (j : ℤ → Obs d (n+1)) (k : ℕ) (lo hi : ℤ) : Prop := ∀ (x : ℤ) (s : ℕ), s ≤ k → lo ≤ x → x+s ≤ hi → Prim H₀ H β P A e N (lump j x s)

variable {k : ℕ} {lo hi : ℤ}

theorem Short.nonneg (hS : Short H₀ H β P A e N j k lo hi) (h : lo ≤ hi) : 0 ≤ A ∧ 0 ≤ e ∧ 0 ≤ N := (hS lo 0 (Nat.zero_le _) le_rfl (by simpa using h)).nonneg

/-- The averaged weights change a total current by currents on short blocks. -/
theorem Short.edge (hH : Hᴴ = H) (hS : Short H₀ H β P A e N j k lo hi) (hw : 0 < w) (hk : 2*w ≤ k) (hlo : lo ≤ a) (hhi : a+h+2*w ≤ hi) (ha : -1 ≤ a) (ha' : a+h+2*w ≤ n+2) :
    Prim H₀ H β P (2*A) (2*e) (2*N) (lump j a h-∑ x ∈ box n, ramp a h w x•j x) := by
  obtain ⟨hA,he,hN⟩ := hS.nonneg (by omega)
  have h₁ : lump j a h-∑ x ∈ box n, ramp a h w x•j x = ∑ t ∈ range w ×ˢ range w, shift w•(lump j a (t.1+t.2)-lump j (a+h) (t.1+t.2)) := by
    have h₂ : ∑ _t ∈ range w ×ˢ range w, shift w = 1 := by
      have : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
      rw [sum_const,card_product,card_range,nsmul_eq_mul,shift]
      push_cast
      field_simp
    rw [ramp_lumps j ha ha']
    conv_lhs => rw [← one_smul ℂ (lump j a h),← h₂,sum_smul]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun t _ => by rw [← smul_sub,lump_shift]
  rw [h₁]
  have k₁ := Prim.sum (Z:=1) (A:=A+A) (e:=e+e) (N:=N+N) (P:=P) (β:=β) hH (range w ×ˢ range w) (fun _ => shift w) (fun t => lump j a (t.1+t.2)-lump j (a+h) (t.1+t.2)) (fun t ht => by
    obtain ⟨h₁,h₂⟩ := mem_product.mp ht
    have h₁ := mem_range.mp h₁
    have h₂ := mem_range.mp h₂
    exact (hS a _ (by omega) hlo (by push_cast; omega)).sub hH (hS (a+h) _ (by omega) (by omega) (by push_cast; omega))) (shift_total hw).le (by positivity) (by positivity) (by positivity)
  exact k₁.mono (by linarith) (by linarith) (by linarith)

/-- The current with the gradient of the weights. -/
theorem Short.slope (hH : Hᴴ = H) (hS : Short H₀ H β P A e N j k lo hi) (hw : 0 < w) (hk : w ≤ k) (hlo : lo+1 ≤ a) (hhi : a+h+2*w ≤ hi) (ha : 0 ≤ a) (ha' : a+h+2*w ≤ n+2) :
    Prim H₀ H β P (2*A/w) (2*e/w) (2*N/w) (∑ x ∈ box n, (ramp a h w x-ramp a h w (x-1))•j (x-1)) := by
  obtain ⟨hA,he,hN⟩ := hS.nonneg (by omega)
  have hw' : (w:ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  have one (x : ℤ) (hx : 0 ≤ x) (hx' : x+2*w ≤ n+2) : ∑ y ∈ box n, tent w (y-x)•j (y-1) = ∑ t ∈ range w, shift w•lump j (x+t-1) w := by
    simp only [tent_eq,sum_smul]
    rw [sum_comm]
    refine sum_congr rfl fun t ht => ?_
    have ht' := mem_range.mp ht
    simp only [mul_smul]
    rw [← smul_sum]
    congr 1
    have h₁ := lump_sum (fun y => j (y-1)) (x:=x+t) (k:=w) (by omega) (by omega) (fun y => slab w (y-x-t)) fun y => by
      unfold slab
      by_cases h : 0 ≤ y-x-t ∧ y-x-t < w
      · rw [ite_eq_left h,ite_eq_left (by omega)]
      · rw [ite_eq_right h,ite_eq_right (by omega)]
    rw [h₁,lump,shift_ico,lump]
    congr 2
    ring
  have h₁ : ∑ x ∈ box n, (ramp a h w x-ramp a h w (x-1))•j (x-1) = ∑ t ∈ range w, shift w•(lump j (a+t-1) w-lump j (a+h+t-1) w) := by
    simp only [ramp_gradient,sub_smul,sum_sub_distrib,smul_sub]
    rw [one a ha (by omega)]
    have := one (a+h) (by omega) (by omega)
    simp only [← sub_sub] at this
    rw [this]
  rw [h₁]
  have k₁ := Prim.sum (Z:=(w:ℝ)⁻¹) (A:=A+A) (e:=e+e) (N:=N+N) (P:=P) (β:=β) hH (range w) (fun _ => shift w) (fun t => lump j (a+t-1) w-lump j (a+h+t-1) w) (fun t ht => by
    have h₁ := mem_range.mp ht
    exact (hS _ _ hk (by omega) (by omega)).sub hH (hS _ _ hk (by omega) (by omega))) (le_of_eq (by rw [sum_const,card_range,nsmul_eq_mul,shift_norm]; field_simp)) (by positivity) (by positivity) (by positivity)
  exact k₁.mono (le_of_eq (by ring)) (le_of_eq (by ring)) (le_of_eq (by ring))

/-- A further average changes the current by currents on short blocks. -/
theorem Short.smear {R : ℕ} (hH : Hᴴ = H) (hS : Short H₀ H β P A e N j k lo hi) (hw : 0 < w) (hR : 0 < R) (hk : 2*R ≤ k) (hlo : lo ≤ a) (hhi : a+h+2*w+2*R ≤ hi) (ha : 0 ≤ a) (ha' : a+h+2*w+2*R ≤ n) :
    Prim H₀ H β P (4*A) (4*e) (4*N) (smeared R (ramp a h w) j) := by
  obtain ⟨hA,he,hN⟩ := hS.nonneg (by omega)
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  let δ := drop (cutoff R R)
  have h₁ (x : ℤ) (hx : ramp a h w x ≠ 0) : ∑ y ∈ box n, δ (y-x)•j y = ∑ r ∈ Icc (R:ℤ) (2*R), δ r•j (x+r) := by
    have := ramp_support hx
    refine sum_bij_ne_zero (fun y _ _ => y-x) (fun y _ hy => ?_) (fun a _ _ b _ _ h => by omega) (fun r hr hne => ⟨x+r,?_,?_,by ring⟩) (fun y _ _ => by simp)
    · have := drop_support hR (left_ne_zero_of_smul hy)
      exact mem_Icc.mpr ⟨this.1,by omega⟩
    · have := mem_Icc.mp hr
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · rwa [add_sub_cancel_left]
  have h₂ (x : ℤ) (hx : ramp a h w x ≠ 0) : ∑ r ∈ Icc (R:ℤ) (2*R), δ r = 1 := by
    have := ramp_support hx
    rw [← drop_sum (n:=n) (x:=x) (R:=R) (t:=R) hR (by omega) (by omega)]
    symm
    refine sum_bij_ne_zero (fun y _ _ => y-x) (fun y _ hy => ?_) (fun a _ _ b _ _ h => by omega) (fun r hr hne => ⟨x+r,?_,?_,by ring⟩) (fun y _ _ => rfl)
    · have := drop_support hR hy
      exact mem_Icc.mpr ⟨this.1,by omega⟩
    · have := mem_Icc.mp hr
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · rwa [add_sub_cancel_left]
  have h₃ : smeared R (ramp a h w) j = ∑ r ∈ Icc (R:ℤ) (2*R), δ r•(∑ x ∈ box n, ramp a h w x•j (x+r)-∑ x ∈ box n, ramp a h w x•j x) := by
    unfold smeared
    simp only [smul_sub,sum_sub_distrib,smul_sum,mul_smul]
    rw [sum_comm (s:=Icc (R:ℤ) (2*R)),sum_comm (s:=Icc (R:ℤ) (2*R)),← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : ramp a h w x = 0
    · simp [hx]
    · simp only [smul_comm (δ _) (ramp a h w x)]
      rw [← smul_sum,← smul_sum,← smul_sum,← sum_smul,h₂ x hx,one_smul,← h₁ x hx]
  have h₄ (r : ℤ) (hr : r ∈ Icc (R:ℤ) (2*R)) : Prim H₀ H β P (2*A) (2*e) (2*N) (∑ x ∈ box n, ramp a h w x•j (x+r)-∑ x ∈ box n, ramp a h w x•j x) := by
    have hr' := mem_Icc.mp hr
    obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ r by omega)
    have h₅ (x : ℤ) : lump (fun y => j (y+q)) x h = lump j (x+q) h := by
      unfold lump
      refine sum_nbij' (fun y => y+q) (fun y => y-q) (fun y hy => ?_) (fun y hy => ?_) (fun y _ => by ring) (fun y _ => by ring) fun _ _ => rfl
      · have := mem_Ico.mp hy; exact mem_Ico.mpr ⟨by omega,by omega⟩
      · have := mem_Ico.mp hy; exact mem_Ico.mpr ⟨by omega,by omega⟩
    rw [ramp_lumps (fun y => j (y+q)) (by omega) (by omega),ramp_lumps j (by omega) (by omega),← sum_sub_distrib]
    have k₁ := Prim.sum (Z:=1) (A:=A+A) (e:=e+e) (N:=N+N) (P:=P) (β:=β) hH (range w ×ˢ range w) (fun _ => shift w) (fun t => lump j (a+(t.1+t.2:ℕ)+h) q-lump j (a+(t.1+t.2:ℕ)) q) (fun t ht => by
      obtain ⟨h₁,h₂⟩ := mem_product.mp ht
      have h₁ := mem_range.mp h₁
      have h₂ := mem_range.mp h₂
      exact (hS _ _ (by omega) (by omega) (by omega)).sub hH (hS _ _ (by omega) (by omega) (by omega))) (shift_total hw).le (by positivity) (by positivity) (by positivity)
    refine Eq.subst (motive:=Prim H₀ H β P (2*A) (2*e) (2*N)) (sum_congr rfl fun t _ => ?_) (k₁.mono (by linarith) (by linarith) (by linarith))
    rw [h₅,← smul_sub]
    congr 1
    have := lump_shift j (a+(t.1+t.2:ℕ)) h q
    rw [← neg_sub,← this,neg_sub]
  rw [h₃]
  have k₂ := Prim.sum (Z:=2) (P:=P) (β:=β) hH (Icc (R:ℤ) (2*R)) δ _ h₄ (by
    refine (sum_le_sum fun r _ => drop_norm R R r).trans ?_
    rw [sum_const,Int.card_Icc,nsmul_eq_mul,show (2*(R:ℤ)+1-R).toNat = R+1 by omega,← div_eq_mul_inv,div_le_iff₀ (by linarith)]
    push_cast
    linarith) (by positivity) (by positivity) (by positivity)
  exact k₂.mono (le_of_eq (by ring)) (le_of_eq (by ring)) (le_of_eq (by ring))

end Kpz.ThermalOrder
