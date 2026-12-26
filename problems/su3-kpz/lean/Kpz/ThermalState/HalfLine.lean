import Kpz.ThermalState.BlockStack

/-!
# Clustering for half-lines in the thermal norm

An operator on the left part of a chain is nearly orthogonal to an operator on its right part, relative to the thermal norm of the first operator and the operator norm of the second one. The state is
expanded in cuts at the bonds of the gap between them. After a cut the two operators are independent, and the probability that there is no cut decreases exponentially.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound

section Abstract
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N x k : ℕ} {M p : ℝ} {X : ℕ → Matrix ι ι ℂ} {E : ℕ → ℕ → Matrix ι ι ℂ}

/-- If there are no cuts from `x` on, the quotients change little after `x`. -/
theorem Recursion.settle (R : Recursion N X E p M) (hE : ∀ j k, x ≤ j → E j k = 0) (V : Matrix ι ι ℂ) (hx : x ≤ k) (hk : k ≤ N) :
    ‖V*X x-V*X k‖ ≤ 1/2*(1-(1/2)^(k-x))*‖V*X x‖ := by
  induction k, hx using Nat.le_induction with
  | base => simp
  | succ k hx ih =>
    have hk' : k < N := hk
    have h₁ := ih hk'.le
    have h₂ : ‖V*X k-V*X (k+1)‖ ≤ 1/4*(1/2)^(k-x)*‖V*X x‖ := by
      rw [R.difference V hk',hE k (k+1) hx,Matrix.mul_zero,add_zero,norm_smul,Real.norm_of_nonneg R.nonneg]
      have h₃ : ‖∑ j ∈ range k, V*X j*(E j (k+1)-E j k)‖ ≤ M*(1/2)^(k-x)*past V X x := by
        have hz (j : ℕ) (_ : j ∈ range k) (hj : j ∉ range x) : V*X j*(E j (k+1)-E j k) = 0 := by
          have : x ≤ j := not_lt.mp fun h => hj (mem_range.mpr h)
          rw [hE j _ this,hE j _ this,sub_zero,Matrix.mul_zero]
        rw [← sum_subset (range_mono hx) hz]
        have hM : 0 ≤ M := (norm_nonneg _).trans (R.edge k hk')
        rw [past,mul_sum]
        refine (norm_sum_le _ _).trans ((sum_le_sum fun j hj => ?_).trans (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ x)) fun j _ _ => by positivity))
        have hj' := mem_range.mp hj
        refine ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (R.step k hk' j (by omega)) (norm_nonneg _))).trans_eq ?_
        rw [show k-j = (k-x)+(x-j) by omega,pow_add]
        ring
      have h₄ := R.past_bound V (hx.trans hk'.le)
      have h₅ : 0 ≤ past V X x := sum_nonneg fun _ _ => by positivity
      calc _ ≤ p*(M*(1/2)^(k-x)*past V X x) := mul_le_mul_of_nonneg_left h₃ R.nonneg
        _ = p*M*((1/2)^(k-x)*past V X x) := by ring
        _ ≤ 1/12*((1/2)^(k-x)*(3*‖V*X x‖)) := by
          have := R.small
          gcongr
        _ = _ := by ring
    refine (norm_sub_le_norm_sub_add_norm_sub _ (V*X k) _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    rw [show k+1-x = k-x+1 by omega,pow_succ]
    ring

theorem Recursion.settled (R : Recursion N X E p M) (hE : ∀ j k, x ≤ j → E j k = 0) (V : Matrix ι ι ℂ) (hx : x ≤ k) (hk : k ≤ N) : ‖V*X k‖ ≤ 3/2*‖V*X x‖ := by
  have h₁ := R.settle hE V hx hk
  have h₂ : 1/2*(1-(1/2:ℝ)^(k-x))*‖V*X x‖ ≤ 1/2*‖V*X x‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    linarith [show (0:ℝ) ≤ (1/2)^(k-x) by positivity]
  have h₃ := norm_sub_norm_le (V*X k) (V*X x)
  rw [norm_sub_rev] at h₃
  linarith

/-- The Cauchy–Schwarz inequality for a positive weight. -/
theorem weighted_cauchy {B : Matrix ι ι ℂ} (hB : 0 ≤ B) (U W : Matrix ι ι ℂ) : ‖ntr (B*(Uᴴ*W))‖^2 ≤ (ntr (B*(Uᴴ*U))).re*(ntr (B*(Wᴴ*W))).re := by
  let Y := CFC.sqrt B
  have hY : Yᴴ = Y := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg B)
  have hY' : Y*Y = B := CFC.sqrt_mul_sqrt_self B
  have e (P Q : Matrix ι ι ℂ) : trace (B*(Pᴴ*Q)) = inner ℂ (hsEquiv (P*Y)) (hsEquiv (Q*Y)) := by
    rw [inner_hsEquiv,conjTranspose_mul,hY,← hY',Matrix.mul_assoc Y Y,trace_mul_comm Y]
    simp only [Matrix.mul_assoc]
  have h := norm_inner_le_norm (𝕜:=ℂ) (hsEquiv (U*Y)) (hsEquiv (W*Y))
  have e' (P : Matrix ι ι ℂ) : (ntr (B*(Pᴴ*P))).re = (Fintype.card ι:ℝ)⁻¹*‖hsEquiv (P*Y)‖^2 := by
    rw [ntr,e,inner_self_eq_norm_sq_to_K,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.re_ofReal_mul]
    norm_cast
  rw [e',e',ntr,e,norm_mul,norm_inv,Complex.norm_natCast,mul_pow]
  calc _ ≤ ((Fintype.card ι:ℝ)⁻¹)^2*(‖hsEquiv (U*Y)‖*‖hsEquiv (W*Y)‖)^2 := by gcongr
    _ = _ := by ring

end Abstract

variable {d n : ℕ} [NeZero d] {F A : Finset ℕ} {j k l x : ℕ}
variable (η : Bond d) (β : ℝ) (n : ℕ)

/-- Signed sum of the weights with cuts in a given set. -/
def cuts (p : ℝ) (F : Finset ℕ) (k : ℕ) : Obs d (n+1) := ∑ S ∈ F.powerset, (-p)^S.card•raw η β n k S

theorem cuts_empty (p : ℝ) (k : ℕ) : cuts η β n p ∅ k = raw η β n k ∅ := by simp [cuts]

theorem cuts_insert (p : ℝ) (hF : F ⊆ range l) (hl : l < k) :
    cuts η β n p (insert l F) k = cuts η β n p F k-p•(cuts η β n p F l*weight (bondEnergy η (fromSite (bonds n k ∅) (l+1))) β) := by
  have hl' : l ∉ F := fun h => notMem_range_self (hF h)
  rw [cuts,sum_powerset_insert hl',cuts,cuts,Finset.sum_mul,Finset.smul_sum,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun S hs => ?_
  have hs' := mem_powerset.mp hs
  rw [card_insert_of_notMem fun h => hl' (hs' h),pow_succ',raw_end η β n (hs'.trans hF) hl,Matrix.smul_mul,smul_smul,neg_mul,neg_smul]

/-- The cut at `l` in terms of the quotients. -/
theorem cut_quotient (D : Obs d (n+1)) (hl : l < k) :
    D*weight (bondEnergy η (fromSite (bonds n k ∅) (l+1))) β = D*raw η (-β) n l ∅*removal η β n l k*raw η β n k ∅ := by
  have h : raw η β n k {l} = raw η β n l ∅*weight (bondEnergy η (fromSite (bonds n k ∅) (l+1))) β := by
    simpa only [insert_empty_eq] using raw_end η β n (empty_subset _) hl
  have h₁ : raw η (-β) n k ∅*raw η β n k ∅ = 1 := weight_neg_mul _ _
  have h₂ : raw η (-β) n l ∅*raw η β n l ∅ = 1 := weight_neg_mul _ _
  rw [removal,h]
  simp only [Matrix.mul_assoc]
  rw [h₁,Matrix.mul_one,← Matrix.mul_assoc (raw η (-β) n l ∅),h₂,Matrix.one_mul]

/-- The quotient by the uncut weight if cuts are allowed only in `A`. -/
def rest (p : ℝ) (A : Finset ℕ) (k : ℕ) : Obs d (n+1) := cuts η β n p (A.filter (· < k)) k*raw η (-β) n k ∅

theorem rest_partial (p : ℝ) (hl : l ≤ k) :
    cuts η β n p (A.filter (· < l)) k*raw η (-β) n k ∅ = 1-p•∑ j ∈ range l, rest η β n p A j*(if j ∈ A then removal η β n j k else 0) := by
  induction l with
  | zero => simp [cuts_empty,raw_unit]
  | succ l ih =>
    have hlk : l < k := hl
    rw [sum_range_succ,smul_add,← sub_sub,← ih hlk.le]
    by_cases h : l ∈ A
    · have e : A.filter (· < l+1) = insert l (A.filter (· < l)) := by
        ext i
        simp only [mem_filter,mem_insert]
        constructor
        · rintro ⟨h₁,h₂⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h₂ with h₃ | h₃
          · exact .inr ⟨h₁,h₃⟩
          · exact .inl h₃
        · rintro (rfl | h₁)
          · exact ⟨h,Nat.lt_succ_self _⟩
          · exact ⟨h₁.1,h₁.2.trans (Nat.lt_succ_self _)⟩
      have h₁ : raw η β n k ∅*raw η (-β) n k ∅ = 1 := raw_unit _ _ _ _ _
      rw [e,cuts_insert η β n p (fun i hi => mem_range.mpr (mem_filter.mp hi).2) hlk,cut_quotient η β n _ hlk,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc _ (raw η β n k ∅),h₁,Matrix.mul_one,ite_eq_left h]
      rfl
    · have e : A.filter (· < l+1) = A.filter (· < l) := by
        ext i
        simp only [mem_filter]
        refine and_congr_right fun h₁ => ⟨fun h₂ => ?_,fun h₂ => h₂.trans (Nat.lt_succ_self _)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h₂ with h₃ | rfl
        · exact h₃
        · exact absurd h₁ h
      rw [e,ite_eq_right h,Matrix.mul_zero,smul_zero,sub_zero]

variable (A) in
theorem rest_recursion {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) (activity η β)) :
    Recursion n (rest η β n p A) (fun j k => if j ∈ A then removal η β n j k else 0) p (control η β) := by
  have h := recursion η β n hp
  have hc := (control_pos η β).le
  refine ⟨?_,fun k _ => rest_partial η β n p le_rfl,fun k hk => ?_,fun k hk j hj => ?_,h.nonneg,h.small⟩
  · exact (rest_partial (A:=A) η β n p (le_refl 0)).trans (by simp)
  · split
    · exact h.edge k hk
    · rw [norm_zero]; exact hc
  · split
    · exact h.step k hk j hj
    · rw [sub_zero,norm_zero]; positivity

theorem cuts_herm (p : ℝ) (F : Finset ℕ) (k : ℕ) : (cuts η β n p F k)ᴴ = cuts η β n p F k := by
  simp only [cuts,conjTranspose_sum,conjTranspose_smul,star_trivial,raw_herm]

theorem cuts_continuous (F : Finset ℕ) (k : ℕ) : Continuous fun t => cuts η β n t F k := by
  unfold cuts
  fun_prop

theorem cuts_unit {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) (activity η β)) (hF : F ⊆ range k) (hk : k ≤ n) : IsUnit (cuts η β n p F k) := by
  have h := (rest_recursion F η β n hp).isUnit hk
  have e : F.filter (· < k) = F := filter_true_of_mem fun i hi => mem_range.mp (hF hi)
  rw [rest,e] at h
  have h₁ : IsUnit (raw η (-β) n k ∅) := by
    have := raw_unit η (-β) n k ∅
    rw [neg_neg] at this
    exact IsUnit.of_mul_eq_one _ this
  exact (IsUnit.mul_iff.mp h).1

theorem cuts_positive {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) (activity η β)) (hF : F ⊆ range k) (hk : k ≤ n) : 0 ≤ cuts η β n p F k := by
  refine (positive_path hp.1 (fun t => cuts η β n t F k) (cuts_continuous _ _ _ _ _) (fun t => cuts_herm _ _ _ _ _ _) (fun t ht => cuts_unit η β n ⟨ht.1,ht.2.trans hp.2⟩ hF hk) ?_).nonneg
  have e : cuts η β n 0 F k = raw η β n k ∅ := by
    rw [cuts,sum_eq_single ∅]
    · simp
    · intro S _ hS
      rw [neg_zero,zero_pow (card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS)),zero_smul]
    · simp
  rw [e]
  exact weight_nonneg (bondEnergy_herm _ _) _

theorem cuts_before (p : ℝ) (F : Finset ℕ) (k : ℕ) : Before (k+1) (cuts η β n p F k) := Avoid.sum _ _ fun S _ => ((bonds_before η k S).boltzmann β).real _

theorem cut_positive {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) (activity η β)) (hF : F ⊆ range l) (hl : l ≤ n) : 0 ≤ cuts η β n p F l*tailWeight η β n l :=
  (commute_separate (cuts_before η β n p F l) (tail_after η β n l)).mul_nonneg (cuts_positive η β n hp hF hl) (weight_nonneg (bondEnergy_herm _ _) _)

/-- A cut has a positive conditional probability at every bond. -/
theorem cut_lower (hF : F ⊆ range l) (hl : l < n) : (1/(2*control η β))•cuts η β n (activity η β) F n ≤ cuts η β n (activity η β) F l*tailWeight η β n l := by
  let p := activity η β
  have hp : p ∈ Set.Icc (0:ℝ) (activity η β) := ⟨(activity_pos η β).le,le_rfl⟩
  have hc := control_pos η β
  let C := cuts η β n p F l*tailWeight η β n l
  let B := cuts η β n p F n
  have hR := rest_recursion F η β n hp
  have eF (k : ℕ) (hk : l ≤ k) : F.filter (· < k) = F := filter_true_of_mem fun i hi => (mem_range.mp (hF hi)).trans_le hk
  have hE : ∀ j k, l ≤ j → (fun j k => if j ∈ F then removal η β n j k else 0) j k = 0 := fun j k hj => ite_eq_right fun h => absurd (mem_range.mp (hF h)) (not_lt.mpr hj)
  have eB : B = rest η β n p F n*raw η β n n ∅ := by
    have h₁ : raw η (-β) n n ∅*raw η β n n ∅ = 1 := weight_neg_mul _ _
    rw [rest,eF n hl.le,Matrix.mul_assoc,h₁,Matrix.mul_one]
  have eC : C = rest η β n p F l*removal η β n l n*raw η β n n ∅ := by
    rw [rest,eF l le_rfl]
    exact cut_quotient η β n _ hl
  have hi : removal η β n l n*(raw η β n n ∅*raw η (-β) n n {l}) = 1 := by
    have h₁ : raw η (-β) n n ∅*raw η β n n ∅ = 1 := weight_neg_mul _ _
    rw [removal,Matrix.mul_assoc,← Matrix.mul_assoc (raw η (-β) n n ∅),h₁,Matrix.one_mul,raw_unit]
  have hn : ‖raw η β n n ∅*raw η (-β) n n {l}‖ ≤ control η β := by
    let i : Fin n := ⟨l,hl⟩
    have h := correction_norm η i (bonds n n ∅) ((bonds n n ∅).erase i) β (erase_agrees _ i)
    rw [← bonds_erase] at h
    exact h.trans (by unfold control; linarith [localityFactor_pos η β])
  have hC : Cᴴ = C := by
    have ht : (tailWeight η β n l)ᴴ = tailWeight η β n l := weight_conjTranspose _ _ (bondEnergy_herm _ _)
    rw [conjTranspose_mul,cuts_herm,ht]
    exact (commute_separate (cuts_before η β n p F l) (tail_after η β n l)).symm.eq
  have hunit : ∀ t ∈ Set.Icc (0:ℝ) (1/(2*control η β)), IsUnit (C-t•B) := by
    intro t ht
    apply IsArtinianRing.isUnit_iff_isRightRegular.mpr
    intro V W he
    change V*(C-t•B) = W*(C-t•B) at he
    refine sub_eq_zero.mp (hR.cancel (V-W) hl.le ?_)
    let Q := V-W
    have h₁ : Q*(rest η β n p F l*removal η β n l n) = t•(Q*rest η β n p F n) := by
      have h₂ : Q*(C-t•B) = 0 := by rw [Matrix.sub_mul,he,sub_self]
      have h₃ : Q*(rest η β n p F l*removal η β n l n)*raw η β n n ∅ = t•(Q*rest η β n p F n)*raw η β n n ∅ := by
        rw [Matrix.mul_sub,sub_eq_zero,eC,eB,Matrix.mul_smul] at h₂
        rw [Matrix.smul_mul,Matrix.mul_assoc Q (rest η β n p F n),← h₂,Matrix.mul_assoc Q]
      have h₄ := congrArg (· * raw η (-β) n n ∅) h₃
      simpa only [Matrix.mul_assoc,raw_unit,Matrix.mul_one,Matrix.smul_mul] using h₄
    have h₂ : Q*rest η β n p F l = t•(Q*rest η β n p F n)*(raw η β n n ∅*raw η (-β) n n {l}) := by
      rw [← h₁,Matrix.mul_assoc,Matrix.mul_assoc,hi,Matrix.mul_one]
    have h₃ := hR.settled hE Q hl.le le_rfl
    have h₄ : ‖Q*rest η β n p F l‖ ≤ 3/4*‖Q*rest η β n p F l‖ := by
      calc _ ≤ t*‖Q*rest η β n p F n‖*control η β := by
            conv_lhs => rw [h₂]
            refine (norm_mul_le _ _).trans ?_
            rw [norm_smul,Real.norm_of_nonneg ht.1]
            exact mul_le_mul_of_nonneg_left hn (mul_nonneg ht.1 (norm_nonneg _))
        _ ≤ 1/(2*control η β)*(3/2*‖Q*rest η β n p F l‖)*control η β := by
            have := ht.2
            gcongr
        _ = _ := by field_simp; ring
    exact norm_le_zero_iff.mp (by linarith)
  have h := (positive_path (by positivity) (fun t => C-t•B) (by fun_prop) (fun t => by
    rw [conjTranspose_sub,conjTranspose_smul,star_trivial,hC,cuts_herm]) hunit (by
      rw [zero_smul,sub_zero]
      exact cut_positive η β n hp hF hl.le)).nonneg
  exact sub_nonneg.mp h

/-- The expansion of the Gibbs weight in the first cut at one of the bonds between `a` and `x`. -/
theorem first_cut (p : ℝ) {a : ℕ} (ha : a ≤ x) (hx : x ≤ n) :
    raw η β n n ∅ = cuts η β n p (Ico a x) n+p•∑ j ∈ Ico a x, cuts η β n p (Ico a j) j*tailWeight η β n j := by
  induction x, ha using Nat.le_induction with
  | base => simp [cuts_empty]
  | succ x ha ih =>
    have e : Ico a (x+1) = insert x (Ico a x) := by
      ext i
      simp only [mem_Ico,mem_insert]
      omega
    rw [ih (by omega),e,cuts_insert η β n p (fun i hi => mem_range.mpr (mem_Ico.mp hi).2) hx,sum_insert (by simp),smul_add]
    change _ = _-p•(_*tailWeight η β n x)+_
    abel

/-- The weight without a cut decreases exponentially with the number of bonds, also after multiplication by a positive operator. -/
theorem no_cut {M : Obs d (n+1)} (hM : 0 ≤ M) {a : ℕ} (ha : a ≤ x) (hx : x ≤ n) :
    (ntr (cuts η β n (activity η β) (Ico a x) n*M)).re ≤ (1-activity η β/(2*control η β))^(x-a)*(ntr (raw η β n n ∅*M)).re := by
  have hp : activity η β ∈ Set.Icc (0:ℝ) (activity η β) := ⟨(activity_pos η β).le,le_rfl⟩
  have hc := control_pos η β
  have hc₁ : 1 ≤ control η β := by
    have : 1 ≤ localityFactor η β := Real.one_le_exp (by positivity)
    unfold control
    linarith
  have ha₁ : activity η β ≤ 1 := by
    unfold activity
    rw [div_le_one hc]
    linarith
  have hr : 0 ≤ 1-activity η β/(2*control η β) := by
    rw [sub_nonneg,div_le_one (by positivity)]
    linarith
  induction x, ha using Nat.le_induction with
  | base => simp [cuts_empty]
  | succ x ha ih =>
    have e : Ico a (x+1) = insert x (Ico a x) := by
      ext i
      simp only [mem_Ico,mem_insert]
      omega
    have hF : Ico a x ⊆ range x := fun i hi => mem_range.mpr (mem_Ico.mp hi).2
    let B := cuts η β n (activity η β) (Ico a x) n
    let C := cuts η β n (activity η β) (Ico a x) x*tailWeight η β n x
    have h₁ : 0 ≤ (ntr ((C-(1/(2*control η β))•B)*M)).re := (Complex.nonneg_iff.mp (nonneg_ntr_product (sub_nonneg.mpr (cut_lower η β n hF hx)) hM)).1
    rw [Matrix.sub_mul,Matrix.smul_mul,ntr_sub,← Complex.coe_smul,ntr_smul,Complex.sub_re,Complex.re_ofReal_mul] at h₁
    have h₂ : (ntr (cuts η β n (activity η β) (Ico a (x+1)) n*M)).re = (ntr (B*M)).re-activity η β*(ntr (C*M)).re := by
      rw [e,cuts_insert η β n _ hF hx,Matrix.sub_mul,Matrix.smul_mul,ntr_sub,← Complex.coe_smul,ntr_smul,Complex.sub_re,Complex.re_ofReal_mul]
      rfl
    rw [h₂,show x+1-a = x-a+1 by omega,pow_succ]
    have h₃ := mul_le_mul_of_nonneg_left (ih (by omega)) hr
    have h₄ := mul_le_mul_of_nonneg_left (sub_nonneg.mp h₁) (activity_pos η β).le
    calc _ ≤ (1-activity η β/(2*control η β))*(ntr (B*M)).re := by
          have : activity η β*(1/(2*control η β)*(ntr (B*M)).re) = activity η β/(2*control η β)*(ntr (B*M)).re := by ring
          linarith
      _ ≤ _ := h₃.trans_eq (by ring)

/-- The weight of the sites after `j` in the state with a field. -/
def tailField (f : One d) (j : ℕ) : Obs d (n+1) := weight (polarized η (fromSite (bonds n n ∅) (j+1)) β f (j+1) (n+1)) 1

/-- The weight of the last sites is the weight of a shorter chain in the same field. -/
theorem pad_field_tail (f : One d) {j k : ℕ} (hr : j+1+k = n) : Kpz.Rows.padL d 0 (n+1) (j+1) (k+1) (weight (fieldEnergy η β f k) 1) = tailField η β n f j := by
  have h : j+1+(k+1) ≤ n+1 := by omega
  have he : untilSite (univ : Finset (Fin n)) (j+1) (j+1+(k+1)) = fromSite univ (j+1) := by
    ext i
    rw [untilSite,mem_filter,and_iff_left (by omega)]
  rw [pad_weight h,pad_field η β f h,tailField,bonds_full,he,show j+1+(k+1) = n+1 by omega]

variable {f : One d}

theorem bonds_field (hf : η.Conserves f) (S : Finset (Fin n)) : Commute (bondEnergy η S) (fieldSites f n 0 (n+1)) :=
  energy_field η S hf fun j _ => ⟨Nat.zero_le _,by omega⟩

/-- The weight of the field on all sites. -/
def fieldWeight (f : One d) (n : ℕ) : Obs d (n+1) := weight (-fieldSites f n 0 (n+1)) 1

theorem raw_field (hf : η.Conserves f) (k : ℕ) (S : Finset ℕ) : Commute (raw η β n k S) (fieldWeight f n) := by
  have h : Commute (-fieldSites f n 0 (n+1)) (bondEnergy η (bonds n k S)) := (bonds_field η n hf (bonds n k S)).symm.neg_left
  exact commute_weight (bondEnergy η (bonds n k S)) β (commute_weight (-fieldSites f n 0 (n+1)) 1 h).symm

theorem cuts_field (hf : η.Conserves f) (p : ℝ) (F : Finset ℕ) (k : ℕ) : Commute (cuts η β n p F k) (fieldWeight f n) :=
  Commute.sum_left _ _ _ fun S _ => (raw_field η β n hf k S).smul_left _

theorem tail_field (hf : η.Conserves f) (j : ℕ) : Commute (tailWeight η β n j) (fieldWeight f n) := by
  have h : Commute (-fieldSites f n 0 (n+1)) (bondEnergy η (fromSite (bonds n n ∅) (j+1))) := (bonds_field η n hf _).symm.neg_left
  exact commute_weight (bondEnergy η (fromSite (bonds n n ∅) (j+1))) β (commute_weight (-fieldSites f n 0 (n+1)) 1 h).symm

/-- The weight of the state with a field is the weight without the field times the weight of the field. -/
theorem field_state (hf : η.Conserves f) : weight (fieldEnergy η β f n) 1 = raw η β n n ∅*fieldWeight f n := by
  rw [fieldEnergy_all,polarized,sub_eq_add_neg,weight_split (((bonds_field η n hf _).smul_left β).neg_right),weight_scale,mul_one,raw,bonds_full]
  rfl

/-- The weight of the field on the last sites joins the weight of the bonds between them. -/
theorem tail_join (hf : η.Conserves f) (j : ℕ) : tailField η β n f j = tailWeight η β n j*weight (-fieldSites f n (j+1) (n+1)) 1 := by
  rw [tailField,polarized,sub_eq_add_neg,weight_split,weight_scale,mul_one]
  · rfl
  · exact ((energy_field η _ hf fun i hi => ⟨(mem_filter.mp hi).2,by omega⟩).smul_left β).neg_right

end Kpz.ThermalState.Block

namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset Block

/-- An operator on the left is nearly orthogonal to an operator on the right whose mean vanishes in all chains obtained by a cut in the gap between them. The state can contain a conserved field, on which the
rate does not depend. -/
theorem half_line {d : ℕ} [NeZero d] (η : Bond d) (β : ℝ) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (f : One d), η.Conserves f → fᴴ = f → ∀ (n a x : ℕ) (U W : Obs d (n+1)), a ≤ x → x ≤ n → Before (a+1) U → After x W →
    (∀ j, a ≤ j → j < x → ntr (tailField η β n f j*W) = 0) →
      ‖gibbs (fieldEnergy η β f n) 1 (Uᴴ*W)‖^2 ≤ ρ^(x-a)*((gibbs (fieldEnergy η β f n) 1 (Uᴴ*U)).re*‖W‖^2) := by
  have hp : activity η β ∈ Set.Icc (0:ℝ) (activity η β) := ⟨(activity_pos η β).le,le_rfl⟩
  have hp₀ := activity_pos η β
  have hc := control_pos η β
  have hc₁ : 1 ≤ Block.control η β := by
    have : 1 ≤ localityFactor η β := Real.one_le_exp (by positivity)
    unfold Block.control
    linarith
  have ha₁ : activity η β < 1 := by
    unfold activity
    rw [div_lt_one hc]
    linarith
  refine ⟨1-activity η β/(2*Block.control η β),?_,by linarith [show 0 < activity η β/(2*Block.control η β) by positivity],fun f hf hh n a x U W ha hx hU hW hz => ?_⟩
  · rw [sub_pos,div_lt_one (by positivity)]
    linarith
  have hH := fieldEnergy_herm η β hh n
  let M := fieldWeight f n
  have hM : 0 ≤ M := weight_nonneg (by rw [conjTranspose_neg,fieldSites_herm hh]) _
  let R := raw η β n n ∅*M
  let B := cuts η β n (activity η β) (Ico a x) n*M
  let S := ∑ j ∈ Ico a x, cuts η β n (activity η β) (Ico a j) j*tailWeight η β n j*M
  have hF (j : ℕ) : Ico a j ⊆ range j := fun i hi => mem_range.mpr (mem_Ico.mp hi).2
  have hB : 0 ≤ B := (cuts_field η β n hf _ _ _).mul_nonneg (cuts_positive η β n hp ((hF x).trans (range_mono hx)) le_rfl) hM
  have eR : R = B+activity η β•S := by
    simp only [R,B,S]
    rw [first_cut η β n (activity η β) ha hx,Matrix.add_mul,Matrix.smul_mul,Finset.sum_mul]
  have eW : weight (fieldEnergy η β f n) 1 = R := field_state η β n hf
  have hZ : 0 < (ntr R).re := by
    have h := normalizer_pos hH 1
    have h₁ := coe_normalizer hH 1
    rw [← eW,← h₁,Complex.ofReal_re]
    exact h
  have eG (X : Obs d (n+1)) : gibbs (fieldEnergy η β f n) 1 X = ntr (R*X)/ntr R := by
    rw [gibbs_ntr hH,eW]
  have eN : ntr R = ((ntr R).re:ℂ) := by
    rw [← eW,← coe_normalizer hH 1,Complex.ofReal_re]
  have hS : ntr (S*(Uᴴ*W)) = 0 := by
    rw [Finset.sum_mul,ntr_sum]
    refine sum_eq_zero fun j hj => ?_
    have hj' := mem_Ico.mp hj
    let M₁ : Obs d (n+1) := weight (-fieldSites f n 0 (j+1)) 1
    let M₂ : Obs d (n+1) := weight (-fieldSites f n (j+1) (n+1)) 1
    have b₁ : Before (j+1) M₁ := Avoid.boltzmann (by simpa only [neg_one_smul] using (fieldSites_before f n 0 (j+1)).smul (-1)) 1
    have b₂ : After (j+1) M₂ := Avoid.boltzmann (by simpa only [neg_one_smul] using (fieldSites_after f n (j+1) (n+1)).smul (-1)) 1
    have e₁ : M = M₁*M₂ := by
      have h : Commute (-fieldSites f n 0 (j+1)) (-fieldSites f n (j+1) (n+1)) := (commute_separate (fieldSites_before f n 0 (j+1)) (fieldSites_after f n (j+1) (n+1))).neg_left.neg_right
      simp only [M,M₁,M₂,fieldWeight]
      rw [← weight_split h,fieldSites_add f (Nat.zero_le (j+1)) (by omega : j+1 ≤ n+1),neg_add]
    have e₂ : cuts η β n (activity η β) (Ico a j) j*tailWeight η β n j*M = cuts η β n (activity η β) (Ico a j) j*M₁*tailField η β n f j := by
      have h := (commute_separate b₁ (tail_after η β n j)).eq
      rw [e₁,tail_join η β n hf j]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (tailWeight η β n j) M₁,← h,Matrix.mul_assoc M₁]
    have b₃ : After (j+1) (tailField η β n f j) := (polarized_after η _ β f (j+1)).boltzmann 1
    rw [e₂,split_trace ((cuts_before η β n _ _ j).mul b₁) b₃ (Before.weaken hU.adjoint (by omega)) (After.weaken hW (by omega)),hz j hj'.1 hj'.2,mul_zero]
  have hS₀ : 0 ≤ S := sum_nonneg fun j hj => ((cuts_field η β n hf _ _ _).mul_left (tail_field η β n hf j)).mul_nonneg (cut_positive η β n hp (hF j) ((mem_Ico.mp hj).2.le.trans hx)) hM
  have hU' : (ntr (B*(Uᴴ*U))).re ≤ (ntr (R*(Uᴴ*U))).re := by
    rw [eR,Matrix.add_mul,Matrix.smul_mul,ntr_add,← Complex.coe_smul,ntr_smul,Complex.add_re,Complex.re_ofReal_mul]
    refine le_add_of_nonneg_right (mul_nonneg hp₀.le ?_)
    exact (Complex.nonneg_iff.mp (nonneg_ntr_product hS₀ (star_mul_self_nonneg U))).1
  have hW' : (ntr (B*(Wᴴ*W))).re ≤ ‖W‖^2*(ntr B).re := by
    have h := (Complex.nonneg_iff.mp (nonneg_ntr_product hB (sub_nonneg.mpr (upper_sq (le_refl ‖W‖))))).1
    rw [Matrix.mul_sub,ntr_sub,Matrix.mul_smul,Matrix.mul_one,← Complex.coe_smul,ntr_smul,Complex.sub_re,Complex.re_ofReal_mul,sub_nonneg] at h
    exact h
  have hT := no_cut η β n hM ha hx
  have hUn : 0 ≤ (ntr (R*(Uᴴ*U))).re := (Complex.nonneg_iff.mp (nonneg_ntr_product (eW ▸ weight_nonneg hH 1) (star_mul_self_nonneg U))).1
  have hmain : ‖ntr (R*(Uᴴ*W))‖^2 ≤ (ntr (R*(Uᴴ*U))).re*(‖W‖^2*((1-activity η β/(2*Block.control η β))^(x-a)*(ntr R).re)) := by
    have e : ntr (R*(Uᴴ*W)) = ntr (B*(Uᴴ*W)) := by
      rw [eR,Matrix.add_mul,Matrix.smul_mul,ntr_add,← Complex.coe_smul,ntr_smul,hS,mul_zero,add_zero]
    rw [e]
    have hWn : 0 ≤ (ntr (B*(Wᴴ*W))).re := (Complex.nonneg_iff.mp (nonneg_ntr_product hB (star_mul_self_nonneg W))).1
    refine (weighted_cauchy hB U W).trans (mul_le_mul hU' (hW'.trans (mul_le_mul_of_nonneg_left hT (sq_nonneg _))) hWn hUn)
  rw [eG,eG,eN,norm_div,Complex.norm_real,Real.norm_of_nonneg hZ.le,div_pow,Complex.div_ofReal_re,div_le_iff₀ (by positivity)]
  refine hmain.trans_eq ?_
  field_simp

end Kpz.ThermalState
