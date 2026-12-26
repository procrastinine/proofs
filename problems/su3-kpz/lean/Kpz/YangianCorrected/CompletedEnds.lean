import Kpz.YangianCorrected.WindowConstruction

/-!
# Terms at the ends of an interval

An interaction between neighbours may contain a term on a single site. The energy of an interval then needs the complete term at its first and last site, while the sum over its
bonds contains only a part. The missing parts can be moved into the end terms of a row. For the first site this uses the matrix of a short interval at the left end, and for the last
site a short interval at the right end, because the later steps of a row do not act on the first site and the earlier steps do not act on the last one.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Window

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A] {P : Steps A} {ε δ : ℝ} {l j w : ℕ}

/-- The change of an operator at the first site by the matrix of the first `w` sites. -/
def firstTurn (P : Steps A) (l w : ℕ) (a : A) : A := a-(((P l (l+w))⁻¹ : unitary A) : A)*a*(P l (l+w) : A)

/-- The change of an operator at the last site by the matrix of the last `w` sites. -/
def lastTurn (P : Steps A) (j w : ℕ) (b : A) : A := b-(P (j-w) j : A)*b*(((P (j-w) j)⁻¹ : unitary A) : A)

/-- An operator that commutes with a row commutes with its inverse. -/
theorem commute_inv {U : unitary A} {F : A} (h : Commute (U : A) F) : Commute ((U⁻¹ : unitary A) : A) F := by
  have k₁ : ((U⁻¹ : unitary A) : A)*(U : A) = 1 := Unitary.coe_star_mul_self _
  have k₂ : (U : A)*((U⁻¹ : unitary A) : A) = 1 := Unitary.coe_mul_star_self _
  calc _ = ((U⁻¹ : unitary A) : A)*(F*(U : A))*((U⁻¹ : unitary A) : A) := by rw [mul_assoc,mul_assoc F,k₂,mul_one]
    _ = F*((U⁻¹ : unitary A) : A) := by rw [← h.eq,← mul_assoc,k₁,one_mul]

/-- After the first sites the matrix of an interval is close to a matrix that does not act on the first site. -/
theorem interval_tail {a : A} {d : ℕ} (hd : d < w) (hw : l+w ≤ j) (hq : ∀ i, l+d ≤ i → i < j → ‖(quotient P l i : A)-quotient P (i-d) i‖ ≤ ε)
    (ha : ∀ i k, l < i → Commute (P i k : A) a) : ∃ R : unitary A, Commute (R : A) a ∧ ‖((P l j*(P l (l+w))⁻¹ : unitary A) : A)-R‖ ≤ ((j-(l+w) : ℕ) : ℝ)*ε := by
  induction j,hw using Nat.le_induction with
  | base => exact ⟨1,Commute.one_left a,by simp⟩
  | succ j hj ih =>
    obtain ⟨R,h₁,h₂⟩ := ih fun i hi hi' => hq i hi (by omega)
    have h₃ := ha (j-d) (j+1) (by omega)
    have h₄ : Commute (((P (j-d) j)⁻¹ : unitary A) : A) a := commute_inv (ha (j-d) j (by omega))
    refine ⟨quotient P (j-d) j*R,(h₃.mul_left h₄).mul_left h₁,?_⟩
    have h₅ : P l (j+1)*(P l (l+w))⁻¹ = quotient P l j*(P l j*(P l (l+w))⁻¹) := by rw [quotient]; group
    rw [h₅]
    refine (product_error _ (P l j*(P l (l+w))⁻¹) _ R).trans ((add_le_add (hq j (by omega) (Nat.lt_succ_self j)) h₂).trans_eq ?_)
    rw [show j+1-(l+w) = (j-(l+w))+1 by omega,Nat.cast_add_one]
    ring

/-- An operator at the first site passes through the matrix of an interval if it is first turned by the matrix of the first sites. -/
theorem first_pass {a : A} {V W R : unitary A} (hR : Commute (R : A) a) (h : ‖((V*W⁻¹ : unitary A) : A)-R‖ ≤ ε) :
    ‖(V : A)*(((W⁻¹ : unitary A) : A)*a*(W : A))-a*V‖ ≤ 2*ε*‖a‖ := by
  let Q : A := ((V*W⁻¹ : unitary A) : A)
  have h₁ : (V : A) = Q*W := by
    change (V : A) = ((V*W⁻¹*W : unitary A) : A)
    rw [inv_mul_cancel_right]
  have h₂ : (V : A)*((W⁻¹ : unitary A) : A) = Q := rfl
  have h₃ : (V : A)*(((W⁻¹ : unitary A) : A)*a*(W : A))-a*V = ((Q-R)*a-a*(Q-R))*W := by
    calc _ = Q*a*W-a*(Q*W) := by rw [← h₁,← h₂]; simp only [mul_assoc]
      _ = (Q*a-a*Q)*W := by noncomm_ring
      _ = ((Q-R)*a-a*(Q-R)+((R:A)*a-a*R))*W := by noncomm_ring
      _ = _ := by rw [hR.eq,sub_self,add_zero]
  rw [h₃,CStarRing.norm_mul_coe_unitary]
  have h₄ : ‖Q-R‖ ≤ ε := h
  have := norm_nonneg a
  calc _ ≤ ‖Q-R‖*‖a‖+‖a‖*‖Q-R‖ := (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ ε*‖a‖+‖a‖*ε := by gcongr
    _ = _ := by ring

/-- The matrices of a long and of a short interval turn an operator at the last site in nearly the same way. -/
theorem last_pass {b : A} {V V' Q Q' : unitary A} (hV : Commute (Q⁻¹*V : unitary A).1 b) (hV' : Commute (Q'⁻¹*V' : unitary A).1 b) (h : ‖(Q : A)-Q'‖ ≤ ε) :
    ‖(V : A)*b-(V' : A)*b*((V'⁻¹ : unitary A) : A)*V‖ ≤ 2*ε*‖b‖ := by
  have turn {V Q : unitary A} (hV : Commute (Q⁻¹*V : unitary A).1 b) : (V : A)*b*((V⁻¹ : unitary A) : A) = (Q : A)*b*((Q⁻¹ : unitary A) : A) := by
    have k₁ : (V : A) = (Q : A)*(Q⁻¹*V : unitary A).1 := by
      change (V : A) = ((Q*(Q⁻¹*V) : unitary A) : A)
      rw [mul_inv_cancel_left]
    have k₂ : (Q⁻¹*V : unitary A).1*((V⁻¹ : unitary A) : A) = ((Q⁻¹ : unitary A) : A) := by
      change ((Q⁻¹*V*V⁻¹ : unitary A) : A) = _
      rw [mul_inv_cancel_right]
    calc _ = (Q : A)*((Q⁻¹*V : unitary A).1*b)*((V⁻¹ : unitary A) : A) := by rw [← mul_assoc,← k₁]
      _ = (Q : A)*b*((Q⁻¹*V : unitary A).1*((V⁻¹ : unitary A) : A)) := by rw [hV.eq]; simp only [mul_assoc]
      _ = _ := by rw [k₂]
  have h₀ (U : unitary A) : ((U⁻¹ : unitary A) : A)*(U : A) = 1 := Unitary.coe_star_mul_self U
  have h₁ : (V : A)*b-(V' : A)*b*((V'⁻¹ : unitary A) : A)*V = ((V : A)*b*((V⁻¹ : unitary A) : A)-(V' : A)*b*((V'⁻¹ : unitary A) : A))*V := by
    rw [sub_mul,mul_assoc ((V : A)*b),h₀,mul_one]
  rw [h₁,CStarRing.norm_mul_coe_unitary,turn hV,turn hV']
  have h₂ : ((Q⁻¹ : unitary A) : A)-((Q'⁻¹ : unitary A) : A) = star ((Q : A)-Q') := (star_sub _ _).symm
  have h₃ : (Q : A)*b*((Q⁻¹ : unitary A) : A)-(Q' : A)*b*((Q'⁻¹ : unitary A) : A) = ((Q : A)-Q')*b*((Q⁻¹ : unitary A) : A)+(Q' : A)*(b*(((Q⁻¹ : unitary A) : A)-((Q'⁻¹ : unitary A) : A))) := by
    noncomm_ring
  rw [h₃,h₂]
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]
  have := norm_nonneg b
  calc _ ≤ ‖(Q : A)-Q'‖*‖b‖+‖b‖*‖star ((Q : A)-Q')‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ ε*‖b‖+‖b‖*ε := by rw [norm_star]; gcongr
    _ = _ := by ring

/-- If the matrix of an interval moves the energy with complete terms at both ends, it also moves the energy without them, up to end terms that act near the same ends. -/
theorem complete_train {a b T X Y : A} {d : ℕ} (hd : d < w) (hw : l+w ≤ j) (hε : 0 ≤ ε) (hq : ∀ i, l+d ≤ i → i < j → ‖(quotient P l i : A)-quotient P (i-d) i‖ ≤ ε)
    (hq' : ‖(quotient P l (j-1) : A)-quotient P (j-w) (j-1)‖ ≤ ε) (ha : ∀ i k, l < i → Commute (P i k : A) a) (hb : ∀ i, Commute (P i (j-1) : A) b)
    (h : ‖(P l j : A)*(T+(a+b)+X)-(T+(a+b)+Y)*P l j‖ ≤ δ) :
    ‖(P l j : A)*(T+(X+firstTurn P l w a))-(T+(Y+lastTurn P j w b))*P l j‖ ≤ δ+2*((j-l : ℕ) : ℝ)*ε*‖a‖+2*ε*‖b‖ := by
  obtain ⟨R,h₁,h₂⟩ := interval_tail hd hw hq ha
  have h₃ := first_pass h₁ h₂
  have hj : j-1+1 = j := by omega
  have h₀ (i : ℕ) : (quotient P i (j-1))⁻¹*P i j = P i (j-1) := by rw [quotient,hj]; group
  have h₄ := last_pass (b:=b) (V:=P l j) (V':=P (j-w) j) (by rw [h₀]; exact hb l) (by rw [h₀]; exact hb (j-w)) hq'
  have h₅ : (P l j : A)*(T+(X+firstTurn P l w a))-(T+(Y+lastTurn P j w b))*P l j =
      ((P l j : A)*(T+(a+b)+X)-(T+(a+b)+Y)*P l j)-((P l j : A)*((((P l (l+w))⁻¹ : unitary A) : A)*a*(P l (l+w) : A))-a*P l j)-
        ((P l j : A)*b-(P (j-w) j : A)*b*(((P (j-w) j)⁻¹ : unitary A) : A)*P l j) := by
    rw [firstTurn,lastTurn]
    noncomm_ring
  rw [h₅]
  have h₆ : ((j-(l+w) : ℕ) : ℝ) ≤ ((j-l : ℕ) : ℝ) := by exact_mod_cast (by omega : j-(l+w) ≤ j-l)
  have h₇ : 2*(((j-(l+w) : ℕ) : ℝ)*ε)*‖a‖ ≤ 2*((j-l : ℕ) : ℝ)*ε*‖a‖ := by
    rw [← mul_assoc]
    gcongr
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h (h₃.trans h₇))) h₄)

theorem turn_size (U : unitary A) (a : A) : ‖a-(U : A)*a*((U⁻¹ : unitary A) : A)‖ ≤ 2*‖a‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]
  linarith

theorem firstTurn_size (P : Steps A) (l w : ℕ) (a : A) : ‖firstTurn P l w a‖ ≤ 2*‖a‖ := by
  have h := turn_size (P l (l+w))⁻¹ a
  rwa [inv_inv] at h

theorem lastTurn_size (P : Steps A) (j w : ℕ) (b : A) : ‖lastTurn P j w b‖ ≤ 2*‖b‖ := turn_size _ b

theorem turn_star (U : unitary A) {a : A} (ha : star a = a) : star (a-(U : A)*a*((U⁻¹ : unitary A) : A)) = a-(U : A)*a*((U⁻¹ : unitary A) : A) := by
  have h₁ : star (((U⁻¹ : unitary A) : A)) = (U : A) := star_star (U : A)
  have h₂ : star (U : A) = ((U⁻¹ : unitary A) : A) := rfl
  rw [star_sub,star_mul,star_mul,h₁,h₂,ha,mul_assoc]

theorem firstTurn_star (P : Steps A) (l w : ℕ) {a : A} (ha : star a = a) : star (firstTurn P l w a) = firstTurn P l w a := by
  have h := turn_star (P l (l+w))⁻¹ ha
  rwa [inv_inv] at h

theorem lastTurn_star (P : Steps A) (j w : ℕ) {b : A} (hb : star b = b) : star (lastTurn P j w b) = lastTurn P j w b := turn_star _ hb

theorem firstTurn_commutes {a F : A} (hP : Commute (P l (l+w) : A) F) (ha : Commute a F) : Commute (firstTurn P l w a) F :=
  ha.sub_left (((commute_inv hP).mul_left ha).mul_left hP)

theorem lastTurn_commutes {b F : A} (hP : Commute (P (j-w) j : A) F) (hb : Commute b F) : Commute (lastTurn P j w b) F :=
  hb.sub_left ((hP.mul_left hb).mul_left (commute_inv hP))

section Truncated
variable {U : Steps A} {e x : ℕ}

omit [CStarRing A] in
theorem quotient_row (T : Steps A) (h : l ≤ j) : quotient (row T) l j = T l j := by rw [quotient,row_step _ h,mul_inv_cancel_right]

/-- An operator that commutes with the rows of an interval commutes with the steps that remember a bounded number of sites. -/
theorem truncate_commute {F : A} (h : ∀ i k, l ≤ i → k ≤ j+1 → Commute (U i k : A) F) (i : ℕ) (hi : i ≤ j) : Commute (truncate U e l i : A) F := by
  rw [truncate,quotient]
  exact (h _ _ (le_max_left _ _) (by omega)).mul_left (commute_inv (h _ _ (le_max_left _ _) (by omega)))

/-- A complete row with a bounded memory and the matrix of its first sites change an operator at the first site by nearly the same amount. -/
theorem first_turn {a : A} (he : 0 < e) (hx : e ≤ x) (hε : 0 ≤ ε) (hq : ∀ l i, l+(e-1) ≤ i → i < x → i ≤ l+e → ‖(quotient U l i : A)-quotient U (i-(e-1)) i‖ ≤ ε)
    (ha : ∀ i k, 0 < i → Commute (U i k : A) a) :
    ‖(((row (truncate U e) 0 x)⁻¹ : unitary A) : A)*a*(row (truncate U e) 0 x : A)-(((row (truncate U e) 0 e)⁻¹ : unitary A) : A)*a*(row (truncate U e) 0 e : A)‖ ≤ 2*(x*ε)*‖a‖ := by
  have hc (i k : ℕ) (hi : 0 < i) : Commute (row (truncate U e) i k : A) a :=
    product_commute fun j _ _ => truncate_commute (j:=j) (fun i' k' hi' _ => ha i' k' (hi.trans_le hi')) j le_rfl
  obtain ⟨R,h₁,h₂⟩ := interval_tail (P:=row (truncate U e)) (l:=0) (w:=e) (j:=x) (d:=e-1) (ε:=ε) (by omega) (by omega) (fun i hi hi' => by
    rw [quotient_row _ (Nat.zero_le i),quotient_row _ (Nat.sub_le _ _),truncate,truncate,Nat.max_eq_left (by omega : i-e ≤ i-(e-1))]
    exact hq _ _ (by omega) hi' (by omega)) hc
  rw [Nat.zero_add] at h₂
  have h₃ : ((x-e : ℕ) : ℝ)*ε ≤ x*ε := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le x e) hε
  have h₄ := first_pass h₁ (h₂.trans h₃)
  let V := row (truncate U e) 0 x
  let W := row (truncate U e) 0 e
  have h₅ : ((V⁻¹ : unitary A) : A)*a*(V : A)-((W⁻¹ : unitary A) : A)*a*(W : A) = -(((V⁻¹ : unitary A) : A)*((V : A)*(((W⁻¹ : unitary A) : A)*a*(W : A))-a*V)) := by
    have k₁ : ((V⁻¹ : unitary A) : A)*(V : A) = 1 := Unitary.coe_star_mul_self _
    rw [mul_sub,← mul_assoc ((V⁻¹ : unitary A) : A) (V : A),k₁,one_mul]
    simp only [mul_assoc]
    abel
  change ‖((V⁻¹ : unitary A) : A)*a*(V : A)-((W⁻¹ : unitary A) : A)*a*(W : A)‖ ≤ _
  rw [h₅,norm_neg,CStarRing.norm_coe_unitary_mul]
  exact h₄

/-- A row with a bounded memory and the matrix of its last sites change an operator at the last site by nearly the same amount. -/
theorem last_turn {b : A} (he : 0 < e) (hx : e ≤ x) (hq : ∀ l i, l+(e-1) ≤ i → i < x → i ≤ l+e → ‖(quotient U l i : A)-quotient U (i-(e-1)) i‖ ≤ ε)
    (hb : ∀ i k, k < x → Commute (U i k : A) b) :
    ‖(row (truncate U e) 0 x : A)*b*(((row (truncate U e) 0 x)⁻¹ : unitary A) : A)-(row (truncate U e) (x-e) x : A)*b*(((row (truncate U e) (x-e) x)⁻¹ : unitary A) : A)‖ ≤ 2*ε*‖b‖ := by
  have hx' : x-1+1 = x := by omega
  have h₀ (i : ℕ) (hi : i ≤ x-1) : (truncate U e i (x-1))⁻¹*row (truncate U e) i x = row (truncate U e) i (x-1) := by
    have k₁ := row_step (truncate U e) hi
    rw [hx'] at k₁
    rw [k₁,inv_mul_cancel_left]
  have hc (i : ℕ) : Commute (row (truncate U e) i (x-1) : A) b :=
    product_commute fun j _ hj => truncate_commute (l:=i) (j:=j) (fun i' k' _ hk' => hb i' k' (by omega)) j le_rfl
  have h₁ : ‖(truncate U e 0 (x-1) : A)-truncate U e (x-e) (x-1)‖ ≤ ε := by
    rw [truncate,truncate,Nat.max_eq_left (by omega : x-1-e ≤ x-e)]
    have := hq (max 0 (x-1-e)) (x-1) (by omega) (by omega) (by omega)
    rwa [show x-1-(e-1) = x-e by omega] at this
  have h₂ := last_pass (b:=b) (V:=row (truncate U e) 0 x) (V':=row (truncate U e) (x-e) x) (Q:=truncate U e 0 (x-1)) (Q':=truncate U e (x-e) (x-1))
    (by rw [h₀ _ (Nat.zero_le _)]; exact hc 0) (by rw [h₀ _ (by omega)]; exact hc (x-e)) h₁
  let V := row (truncate U e) 0 x
  let W := row (truncate U e) (x-e) x
  have h₃ : (V : A)*b*((V⁻¹ : unitary A) : A)-(W : A)*b*((W⁻¹ : unitary A) : A) = ((V : A)*b-(W : A)*b*((W⁻¹ : unitary A) : A)*V)*((V⁻¹ : unitary A) : A) := by
    have k₁ : (V : A)*((V⁻¹ : unitary A) : A) = 1 := Unitary.coe_mul_star_self _
    rw [sub_mul,mul_assoc _ (V : A),k₁,mul_one]
  change ‖(V : A)*b*((V⁻¹ : unitary A) : A)-(W : A)*b*((W⁻¹ : unitary A) : A)‖ ≤ _
  rw [h₃,CStarRing.norm_mul_coe_unitary]
  exact h₂

omit [CStarRing A] in
/-- The matrix of the last sites in a row with a bounded memory. -/
theorem row_window (h : ∀ l, U l l = 1) (hx : l ≤ x) (he : x ≤ l+e) : row (truncate U e) l x = U l x := by
  induction x,hx using Nat.le_induction with
  | base => rw [h,row,product_empty _ le_rfl]
  | succ n hn ih => rw [row_step _ hn,ih (by omega),truncate,Nat.max_eq_left (by omega),quotient,inv_mul_cancel_right]

end Truncated

end Kpz.Yangian.Corrected.Window
