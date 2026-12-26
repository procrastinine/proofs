import Kpz.ThermalOrder.Sums

/-!
# Sums of products of separated operators

Each summand is a product of two operators on separated intervals. If one factor of two distant summands is isolated from the other three factors and has mean zero, the summands are nearly
orthogonal. The mean square of the sum is then bounded by the products of the mean squares.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.ThermalState Kpz.ThermalTransport
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ} [NeZero d] {H : Obs d n} {β C κ g : ℝ}

/-- The mean square of an operator with mean zero. -/
theorem dev_sq {X : Obs d n} (hH : Hᴴ = H) (h : gibbs H β X = 0) : (gibbs H β (Xᴴ*X)).re = deviation H β X^2 := by
  have e : covariance H X X β = gibbs H β (Xᴴ*X) := by rw [covariance,connected,h,mul_zero,sub_zero]
  rw [deviation,Real.sq_sqrt (covariance_nonneg _ _ _ hH),e]

/-- One operator is separated by a gap `g` from a family of others, all on the same side of it. -/
def Alone (g : ℝ) (X : Obs d n) (S : Set (Obs d n)) : Prop :=
  ∃ a b : ℝ, a+g ≤ b ∧ ((Avoid (fun i => a < (i.val:ℝ)) X ∧ ∀ Y ∈ S, Avoid (fun i => (i.val:ℝ) < b) Y) ∨ (Avoid (fun i => (i.val:ℝ) < b) X ∧ ∀ Y ∈ S, Avoid (fun i => a < (i.val:ℝ)) Y))

omit [NeZero d] in
theorem Alone.subset {X : Obs d n} {S T : Set (Obs d n)} (h : Alone g X S) (hs : T ⊆ S) : Alone g X T := by
  obtain ⟨a,b,hab,h | h⟩ := h
  · exact ⟨a,b,hab,.inl ⟨h.1,fun Y hY => h.2 Y (hs hY)⟩⟩
  · exact ⟨a,b,hab,.inr ⟨h.1,fun Y hY => h.2 Y (hs hY)⟩⟩

theorem Alone.commute {X Y : Obs d n} (h : Alone g X {Y}) (hg : 0 < g) : Commute X Y := by
  obtain ⟨a,b,hab,h | h⟩ := h
  · exact commute_real (by linarith) h.1 (h.2 Y rfl)
  · exact (commute_real (by linarith) (h.2 Y rfl) h.1).symm

/-- The expectation of a product with a separated factor. -/
theorem Alone.connected (hR : Rates H β C κ) {X Y : Obs d n} (h : Alone g X {Y}) (hg : 0 < g) :
    ‖gibbs H β (X*Y)-gibbs H β X*gibbs H β Y‖ ≤ C*Real.exp (-(κ*g))*(‖X‖*‖Y‖) := by
  have hC := hR.one_le
  have hκ := hR.pos
  have hc := h.commute hg
  obtain ⟨a,b,hab,h | h⟩ := h
  · refine (hR.apart X Y a b (by linarith) h.1 (h.2 Y rfl)).trans ?_
    rw [mul_assoc]
    have : Real.exp (-(κ*(b-a))) ≤ Real.exp (-(κ*g)) := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hκ.le))
    gcongr
  · have k := hR.apart Y X a b (by linarith) (h.2 Y rfl) h.1
    rw [ThermalState.connected,← hc.eq,mul_comm (gibbs H β Y)] at k
    refine k.trans ?_
    rw [mul_assoc,mul_comm ‖Y‖]
    have : Real.exp (-(κ*(b-a))) ≤ Real.exp (-(κ*g)) := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hκ.le))
    gcongr

/-- An isolated factor with mean zero makes an expectation small. -/
theorem Alone.small (hR : Rates H β C κ) {X Y : Obs d n} (h : Alone g X {Y}) (hg : 0 < g) (hz : gibbs H β X = 0) : ‖gibbs H β (X*Y)‖ ≤ C*Real.exp (-(κ*g))*(‖X‖*‖Y‖) := by
  have := h.connected hR hg
  rwa [hz,zero_mul,sub_zero] at this

/-- The mean square of a product of two separated operators. -/
theorem Alone.square (hR : Rates H β C κ) {X Y : Obs d n} (h : Alone g X {Y}) (hg : 0 < g) {s t S T : ℝ} (hs : (gibbs H β (Xᴴ*X)).re ≤ s) (ht : (gibbs H β (Yᴴ*Y)).re ≤ t) (hS : ‖X‖ ≤ S) (hT : ‖Y‖ ≤ T) :
    ‖gibbs H β ((X*Y)ᴴ*(X*Y))‖ ≤ s*t+C*Real.exp (-(κ*g))*(S^2*T^2) := by
  have hC := hR.one_le
  have hH := hR.herm
  have hc := h.commute hg
  have h' : Alone g (Xᴴ*X) {Yᴴ*Y} := by
    obtain ⟨a,b,hab,h | h⟩ := h
    · exact ⟨a,b,hab,.inl ⟨h.1.adjoint.mul h.1,by rintro _ rfl; exact (h.2 Y rfl).adjoint.mul (h.2 Y rfl)⟩⟩
    · exact ⟨a,b,hab,.inr ⟨h.1.adjoint.mul h.1,by rintro _ rfl; exact (h.2 Y rfl).adjoint.mul (h.2 Y rfl)⟩⟩
  have hc' : Commute (Xᴴ*X) Yᴴ := by
    obtain ⟨a,b,hab,h | h⟩ := h
    · exact commute_real (by linarith) (h.1.adjoint.mul h.1) (h.2 Y rfl).adjoint
    · exact (commute_real (by linarith) (h.2 Y rfl).adjoint (h.1.adjoint.mul h.1)).symm
  have e : (X*Y)ᴴ*(X*Y) = Xᴴ*X*(Yᴴ*Y) := by
    rw [conjTranspose_mul]
    calc _ = Yᴴ*(Xᴴ*X)*Y := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hc'.eq]; simp only [Matrix.mul_assoc]
  have hr (Z : Obs d n) : ‖gibbs H β (Zᴴ*Z)‖ = (gibbs H β (Zᴴ*Z)).re := by
    have h₁ : ((gibbs H β (Zᴴ*Z)).re:ℂ) = gibbs H β (Zᴴ*Z) := by
      apply Complex.conj_eq_iff_re.mp
      rw [Kpz.ThermalTransport.gibbs_star _ _ _ hH,conjTranspose_mul,conjTranspose_conjTranspose]
    rw [← h₁,Complex.norm_real,Real.norm_of_nonneg,Complex.ofReal_re]
    rw [gibbs_norm_sq H Z β hH]
    have := partition_pos H β hH
    positivity
  have hn (Z : Obs d n) {U : ℝ} (hU : ‖Z‖ ≤ U) : ‖Zᴴ*Z‖ ≤ U^2 := by
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose,sq]
    exact mul_le_mul hU hU (norm_nonneg _) ((norm_nonneg _).trans hU)
  have k := h'.connected hR hg
  rw [e]
  have h₁ := norm_le_norm_sub_add (gibbs H β (Xᴴ*X*(Yᴴ*Y))) (gibbs H β (Xᴴ*X)*gibbs H β (Yᴴ*Y))
  rw [norm_mul,hr,hr] at h₁
  have hy₀ : 0 ≤ (gibbs H β (Yᴴ*Y)).re := (norm_nonneg _).trans_eq (hr Y)
  have hx₀ : 0 ≤ s := ((norm_nonneg _).trans_eq (hr X)).trans hs
  have h₂ : (gibbs H β (Xᴴ*X)).re*(gibbs H β (Yᴴ*Y)).re ≤ s*t := mul_le_mul hs ht hy₀ hx₀
  have h₃ : C*Real.exp (-(κ*g))*(‖Xᴴ*X‖*‖Yᴴ*Y‖) ≤ C*Real.exp (-(κ*g))*(S^2*T^2) := by
    have := hn X hS
    have := hn Y hT
    gcongr
  linarith

variable {K J : ℕ} {X Y : ℕ → Obs d n} {s t S T : ℝ}

/-- The mean square of a sum of products of separated operators. -/
theorem product_sum (hR : Rates H β C κ) (hg : 0 < g) (hJ : 0 < J) (hz : ∀ i < K, gibbs H β (X i) = 0) (hs : ∀ i < K, (gibbs H β ((X i)ᴴ*X i)).re ≤ s) (ht : ∀ i < K, (gibbs H β ((Y i)ᴴ*Y i)).re ≤ t)
    (hS : ∀ i < K, ‖X i‖ ≤ S) (hT : ∀ i < K, ‖Y i‖ ≤ T) (hxy : ∀ i < K, Alone g (X i) {Y i})
    (ho : ∀ i < K, ∀ j < K, i+J ≤ j → Alone g (X i) {Y i,X j,Y j} ∨ Alone g (X j) {Y j,X i,Y i}) :
    deviation H β (∑ i ∈ range K, X i*Y i)^2 ≤ K*(2*J*(s*t)+(2*J+K)*(C*Real.exp (-(κ*g))*(S^2*T^2))) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [range_zero,sum_empty,dev_zero hR.herm]
    simp
  have hH := hR.herm
  have hC := hR.one_le
  let e := C*Real.exp (-(κ*g))*(S^2*T^2)
  let P := s*t+e
  have hsq (i : ℕ) (hi : i < K) : ‖gibbs H β ((X i*Y i)ᴴ*(X i*Y i))‖ ≤ P := (hxy i hi).square hR hg (hs i hi) (ht i hi) (hS i hi) (hT i hi)
  have hP : 0 ≤ P := (norm_nonneg _).trans (hsq 0 hK)
  have he : 0 ≤ e := by positivity
  have hclose (i j : ℕ) (hi : i < K) (hj : j < K) : ‖gibbs H β ((X i*Y i)ᴴ*(X j*Y j))‖ ≤ P := by
    refine le_of_sq_le_sq ((gibbs_cauchy H _ _ β hH).trans ?_) hP
    rw [sq P]
    have h₁ := (Complex.re_le_norm _).trans (hsq i hi)
    have h₂ := (Complex.re_le_norm _).trans (hsq j hj)
    refine mul_le_mul h₁ h₂ ?_ hP
    rw [gibbs_norm_sq H _ β hH]
    have := partition_pos H β hH
    positivity
  have hsym (i j : ℕ) : ‖gibbs H β ((X i*Y i)ᴴ*(X j*Y j))‖ = ‖gibbs H β ((X j*Y j)ᴴ*(X i*Y i))‖ := by
    rw [← Complex.norm_conj,Kpz.ThermalTransport.gibbs_star _ _ _ hH,conjTranspose_mul ((X i*Y i)ᴴ),conjTranspose_conjTranspose]
  have hiso (i j : ℕ) (hi : i < K) (hj : j < K) (h : Alone g (X i) {Y i,X j,Y j}) : ‖gibbs H β ((X i*Y i)ᴴ*(X j*Y j))‖ ≤ e := by
    have h₁ : Alone g (X i)ᴴ {(Y i)ᴴ*(X j*Y j)} := by
      obtain ⟨a,b,hab,h | h⟩ := h
      · exact ⟨a,b,hab,.inl ⟨h.1.adjoint,by rintro _ rfl; exact (h.2 _ (by simp)).adjoint.mul ((h.2 (X j) (by simp)).mul (h.2 (Y j) (by simp)))⟩⟩
      · exact ⟨a,b,hab,.inr ⟨h.1.adjoint,by rintro _ rfl; exact (h.2 _ (by simp)).adjoint.mul ((h.2 (X j) (by simp)).mul (h.2 (Y j) (by simp)))⟩⟩
    have hc := ((h.subset (by simp : ({Y i} : Set _) ⊆ _)).commute hg).eq
    have h₂ : (X i*Y i)ᴴ*(X j*Y j) = (X i)ᴴ*((Y i)ᴴ*(X j*Y j)) := by
      rw [hc,conjTranspose_mul,Matrix.mul_assoc]
    have h₃ : gibbs H β (X i)ᴴ = 0 := by rw [← Kpz.ThermalTransport.gibbs_star _ _ _ hH,hz i hi,map_zero]
    rw [h₂]
    refine (h₁.small hR hg h₃).trans ?_
    have h₄ : ‖(X i)ᴴ‖*‖(Y i)ᴴ*(X j*Y j)‖ ≤ S^2*T^2 := by
      have a₁ := hS i hi
      have a₂ := hS j hj
      have a₃ := hT i hi
      have a₄ := hT j hj
      have hS₀ := (norm_nonneg _).trans a₁
      have hT₀ := (norm_nonneg _).trans a₃
      have b₁ : ‖X j*Y j‖ ≤ S*T := (norm_mul_le _ _).trans (mul_le_mul a₂ a₄ (norm_nonneg _) hS₀)
      have b₂ : ‖(Y i)ᴴ*(X j*Y j)‖ ≤ T*(S*T) := (norm_mul_le _ _).trans (mul_le_mul ((Matrix.l2_opNorm_conjTranspose _).trans_le a₃) b₁ (norm_nonneg _) hT₀)
      calc _ ≤ S*(T*(S*T)) := mul_le_mul ((Matrix.l2_opNorm_conjTranspose _).trans_le a₁) b₂ (norm_nonneg _) hS₀
        _ = _ := by ring
    simp only [e]
    gcongr
  have hrow (i : ℕ) (hi : i ∈ range K) : ∑ j ∈ range K, ‖gibbs H β ((X i*Y i)ᴴ*(X j*Y j))‖ ≤ 2*J*P+K*e := by
    have hi' := mem_range.mp hi
    have h₁ (j : ℕ) (hj : j ∈ range K) : ‖gibbs H β ((X i*Y i)ᴴ*(X j*Y j))‖ ≤ (if j ∈ Ico (i+1-J) (i+J) then P else 0)+e := by
      have hj' := mem_range.mp hj
      split
      · linarith [hclose i j hi' hj']
      · rename_i h
        rw [mem_Ico] at h
        rw [zero_add]
        rcases Nat.lt_or_ge j i with hij | hij
        · rcases ho j hj' i hi' (by omega) with h | h
          · rw [hsym]
            exact hiso j i hj' hi' h
          · exact hiso i j hi' hj' h
        · rcases ho i hi' j hj' (by omega) with h | h
          · exact hiso i j hi' hj' h
          · rw [hsym]
            exact hiso j i hj' hi' h
    refine (sum_le_sum h₁).trans ?_
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ hP) le_rfl
    have : ((range K).filter fun j => j ∈ Ico (i+1-J) (i+J)).card ≤ 2*J := by
      refine (card_le_card (show _ ⊆ Ico (i+1-J) (i+J) from fun j hj => (mem_filter.mp hj).2)).trans ?_
      rw [Nat.card_Ico]
      omega
    exact_mod_cast this
  have hG := gram_sum (β:=β) hH (range K) (fun _ => 1) (fun i => X i*Y i) hrow
  simp only [one_smul,norm_one,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at hG
  have h₀ : 0 ≤ (gibbs H β ((∑ i ∈ range K, X i*Y i)ᴴ*∑ i ∈ range K, X i*Y i)).re := by
    rw [gibbs_norm_sq H _ β hH]
    have := partition_pos H β hH
    positivity
  calc _ ≤ √(gibbs H β ((∑ i ∈ range K, X i*Y i)ᴴ*∑ i ∈ range K, X i*Y i)).re^2 := pow_le_pow_left₀ (dev_nonneg _ _ _) (deviation_le _ _ _ hH) 2
    _ ≤ (2*J*P+K*e)*K := by rw [Real.sq_sqrt h₀]; exact hG
    _ = _ := by simp only [P,e]; ring

end Kpz.ThermalOrder
