import Kpz.ThermalOrder.Bulk

/-!
# Conserved sums of ordered pairs

The hypotheses concern charges of one site, a skew matrix and a local correction. They determine the operators in every open chain, and all constants are uniform in its length.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two)
open Kpz.ThermalState.Block (sumSpin)
open scoped Matrix.Norms.L2Operator

variable {d w w' m : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ : One d} {ι : Type} [Fintype ι] {D : ι → One d} {c : ι × ι → ℝ} {Z : Obs d w} {U : Obs d w'}

/-- Conserved traceless charges with mean zero at every site of every open chain, in the state with the field `ψ`. -/
structure Charges (η : Bond d) (β : ℝ) (ψ : One d) (D : ι → One d) : Prop where
  field : Admissible η ψ
  traceless : ∀ i, trace (D i) = 0
  herm : ∀ i, (D i)ᴴ = D i
  conserved : ∀ i, η.Conserves (D i)
  zero : ∀ i n, ∀ x : Fin (n+1), gibbs (fieldEnergy η β ψ n) 1 (loc x (D i)) = 0

/-- The local form of the conservation of an ordered sum with a correction. -/
structure Conserved (η : Bond d) (D : ι → One d) (c : ι × ι → ℝ) (Z : Obs d w) (U : Obs d w') (m : ℕ) : Prop where
  skew : ∀ p, c p.swap = -c p
  order : ∀ (n : ℕ) (x : ℤ), m ≤ x → x+m ≤ n → dot (η.HZ 0 (n+1)) (placeAt Z n x)+
    ∑ p, (c p:ℂ)•(spinAt (D p.1) n x*placeAt (η.jcur2 (D p.2)) n x-placeAt (η.jcur2 (D p.1)) n x*spinAt (D p.2) n (x+1)) = placeAt U n (x-1)-placeAt U n x

/-- One bound for all norms. -/
def scaleOf (η : Bond d) (D : ι → One d) (c : ι × ι → ℝ) (Z : Obs d w) (U : Obs d w') : ℝ := 1+∑ i, (‖D i‖+‖η.jcur2 (D i)‖)+∑ p, |c p|+(‖Z‖+‖U‖)

theorem scaleOf_bounds (η : Bond d) (D : ι → One d) (c : ι × ι → ℝ) (Z : Obs d w) (U : Obs d w') :
    1 ≤ scaleOf η D c Z U ∧ (∀ i, ‖D i‖ ≤ scaleOf η D c Z U ∧ ‖η.jcur2 (D i)‖ ≤ scaleOf η D c Z U) ∧ (∀ p, |c p| ≤ scaleOf η D c Z U) ∧ ‖Z‖ ≤ scaleOf η D c Z U ∧ ‖U‖ ≤ scaleOf η D c Z U := by
  have h₁ : 0 ≤ ∑ i, (‖D i‖+‖η.jcur2 (D i)‖) := sum_nonneg fun _ _ => by positivity
  have h₂ : 0 ≤ ∑ p, |c p| := sum_nonneg fun _ _ => abs_nonneg _
  have h₃ := norm_nonneg Z
  have h₄ := norm_nonneg U
  have h₅ (i : ι) : ‖D i‖+‖η.jcur2 (D i)‖ ≤ ∑ i, (‖D i‖+‖η.jcur2 (D i)‖) := single_le_sum (f:=fun i => ‖D i‖+‖η.jcur2 (D i)‖) (fun _ _ => by positivity) (mem_univ i)
  have h₆ (p : ι × ι) : |c p| ≤ ∑ p, |c p| := single_le_sum (f:=fun p => |c p|) (fun _ _ => abs_nonneg _) (mem_univ p)
  unfold scaleOf
  exact ⟨by linarith,fun i => ⟨by linarith [h₅ i,norm_nonneg (η.jcur2 (D i))],by linarith [h₅ i,norm_nonneg (D i)]⟩,fun p => by linarith [h₆ p],by linarith,by linarith⟩

omit [Fintype ι] in
theorem spin_field (h : Charges η β ψ D) {b : ℝ} (l n : ℕ) (i : ι) (hb : ‖D i‖ ≤ b) : Field (fieldEnergy η β ψ n) 1 l b (spinAt (D i) n) := by
  refine ⟨fun x => spinAt_near _ _ _ _,fun x => (spinAt_norm _ _ _).trans hb,fun x => ?_⟩
  by_cases hx : 0 ≤ x ∧ x ≤ n
  · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le hx.1
    rw [show spinAt (D i) n k = loc (⟨k,by omega⟩ : Fin (n+1)) (D i) from spinAt_loc (D i) (⟨k,by omega⟩ : Fin (n+1))]
    exact h.zero i n _
  · rw [spinAt_outside _ hx]
    simp [gibbs]

/-- The current of a conserved charge as a family of local operators. -/
theorem place_field (hψ : Admissible η ψ) {q : One d} (hc : η.Conserves q) {b : ℝ} {l : ℕ} (hl : 3 ≤ l) (n : ℕ) (hb : ‖η.jcur2 q‖ ≤ b) (t : ℤ) (ht : |t| ≤ 1) :
    Field (fieldEnergy η β ψ n) 1 l b fun x => placeAt (η.jcur2 q) n (x-t) := by
  refine ⟨fun x => (placeAt_near _ _ _).move ?_,fun x => (placeAt_norm _ _ _).trans hb,fun x => current_mean hψ hc n _⟩
  have h₁ : |(((x-t:ℤ):ℝ))-x| ≤ 1 := by
    push_cast
    rw [sub_sub_cancel_left,abs_neg]
    exact_mod_cast ht
  have h₂ : (3:ℝ) ≤ l := by exact_mod_cast hl
  push_cast at h₁ ⊢
  linarith

omit [Fintype ι] in
theorem current_field (h : Charges η β ψ D) {b : ℝ} {l : ℕ} (hl : 3 ≤ l) (n : ℕ) (i : ι) (hb : ‖η.jcur2 (D i)‖ ≤ b) (t : ℤ) (ht : |t| ≤ 1) :
    Field (fieldEnergy η β ψ n) 1 l b fun x => placeAt (η.jcur2 (D i)) n (x-t) := place_field h.field (h.conserved i) hl n hb t ht

theorem Charges.pairing (h : Charges η β ψ D) (hZ : Conserved η D c Z U m) (n : ℕ) :
    Pairing (η.HZ 0 (n+1)) (fieldEnergy η β ψ n) 1 (w+w'+3) (scaleOf η D c Z U) (fun i => spinAt (D i) n) (fun i => placeAt (η.jcur2 (D i)) n) (fun p => (c p:ℂ)) (placeAt Z n) (fun x => placeAt U n (x-1)) m := by
  obtain ⟨-,h₁,h₂,h₃,h₄⟩ := scaleOf_bounds η D c Z U
  refine ⟨fun i => spin_field h _ n i (h₁ i).1,fun i => ?_,fun i => current_field h (by omega) n i (h₁ i).2 1 (by norm_num),fun i x hx => spinAt_outside _ hx,
    fun i x hx => placeAt_outside _ (by push_cast; omega),fun i x => spin_flow (h.conserved i) n x,fun p => ?_,fun p => ?_,fun x => ⟨?_,(placeAt_norm _ _ _).trans h₃⟩,
    fun x => ⟨?_,(placeAt_norm _ _ _).trans h₄⟩,fun x hx hx' => by rw [add_sub_cancel_right]; exact hZ.order n x hx hx'⟩
  · simpa using current_field h (l:=w+w'+3) (by omega) n i (h₁ i).2 0 (by norm_num)
  · rw [Complex.norm_real]
    exact h₂ p
  · rw [hZ.skew p,Complex.ofReal_neg]
  · refine (placeAt_near _ _ _).mono ?_
    push_cast
    linarith [show (0:ℝ) ≤ w' from Nat.cast_nonneg w']
  · refine (placeAt_near _ _ _).move ?_
    push_cast
    rw [sub_sub_cancel_left,abs_neg,abs_one]
    linarith [show (0:ℝ) ≤ w from Nat.cast_nonneg w]

omit [NeZero d] in
theorem Rates.slower {n : ℕ} {H : Obs d n} {C κ κ' : ℝ} (h : Rates H β C κ) (h₀ : 0 < κ') (hκ : κ' ≤ κ) : Rates H β C κ' := by
  have hC := h.one_le
  refine ⟨h.herm,hC,h₀,fun X Y a b hab hx hy => (h.apart X Y a b hab hx hy).trans ?_,fun m hm hm' l G hG S hS J s P hP hs a => (h.words m hm hm' l G hG S hS s P hP hs a).trans ?_⟩
  · have : Real.exp (-(κ*(b-a))) ≤ Real.exp (-(κ'*(b-a))) := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hκ (by linarith)))
    gcongr
  · have : Real.exp (-(κ*(S/4-2*l))) ≤ Real.exp (-(κ'*(S/4-2*l))) := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hκ (by linarith)))
    gcongr

omit [Fintype ι] in
theorem gibbs_neutral {n : ℕ} (h : Charges η β ψ D) (i e : ι) (x : ℤ) : ∑ z ∈ box n, gibbs (fieldEnergy η β ψ n) 1 (sym (placeAt (η.jcur2 (D i)) n x) (spinAt (D e) n z)) = 0 := by
  rw [← gibbs_sum,← map_sum,spinAt_total,sym_apply,gibbs_smul,gibbs_add,(current_total h.field (h.conserved i) (h.conserved e) n x).1,(current_total h.field (h.conserved i) (h.conserved e) n x).2,add_zero,mul_zero]

omit [Fintype ι] in
/-- The contraction of a current with a charge is exponentially small. -/
theorem neutral_bulk {n l L : ℕ} {C κ b : ℝ} (hR : Rates (fieldEnergy η β ψ n) 1 C κ) {A : ℤ → Obs d (n+1)} (e : ι) (hz : ∀ x, ∑ z ∈ box n, gibbs (fieldEnergy η β ψ n) 1 (sym (A x) (spinAt (D e) n z)) = 0) (hb : 0 ≤ b) (hj : Field (fieldEnergy η β ψ n) 1 l b A)
    (hs : Field (fieldEnergy η β ψ n) 1 l b (spinAt (D e) n)) (hL : 8*l < L) (x : ℤ) :
    ‖gibbs (fieldEnergy η β ψ n) 1 (merge L A (spinAt (D e) n) x)-0‖ ≤ C*b^2*tail κ l n L/(n+3)^2 := by
  have hC := hR.one_le
  have hκ := hR.pos
  have hL' : 8*(l:ℝ) < L := by exact_mod_cast hL
  have hl : (0:ℝ) ≤ l := Nat.cast_nonneg l
  have h₁ : gibbs (fieldEnergy η β ψ n) 1 (merge L A (spinAt (D e) n) x) =
      -∑ z ∈ (box n).filter (fun z => ¬|z-x| < L), gibbs (fieldEnergy η β ψ n) 1 (sym (A x) (spinAt (D e) n z)) := by
    rw [eq_neg_iff_add_eq_zero,merge,gibbs_sum,close,sum_filter_add_sum_filter_not]
    exact hz x
  rw [sub_zero,h₁,norm_neg]
  have h₂ : ∀ z ∈ (box n).filter (fun z => ¬|z-x| < L), ‖gibbs (fieldEnergy η β ψ n) 1 (sym (A x) (spinAt (D e) n z))‖ ≤ C*b^2*Real.exp (-(κ*((L:ℝ)/4-2*l))) := by
    intro z hz
    have hz' : (L:ℝ) ≤ |(x:ℝ)-z| := by
      rw [abs_sub_comm]
      exact_mod_cast not_lt.mp (mem_filter.mp hz).2
    have hz'' : (L:ℝ) ≤ |(z:ℝ)-x| := by rwa [abs_sub_comm]
    have k₁ := far_mean hR hj hs hb (x:=x) (y:=z) (by linarith)
    have k₂ := far_mean hR hs hj hb (x:=z) (y:=x) (by linarith)
    have e₁ : Real.exp (-(κ*(|(x:ℝ)-z|-2*l))) ≤ Real.exp (-(κ*((L:ℝ)/4-2*l))) := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hκ.le))
    have e₂ : Real.exp (-(κ*(|(z:ℝ)-x|-2*l))) ≤ Real.exp (-(κ*((L:ℝ)/4-2*l))) := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hκ.le))
    have k₃ : C*Real.exp (-(κ*(|(x:ℝ)-z|-2*l)))*b^2 ≤ C*b^2*Real.exp (-(κ*((L:ℝ)/4-2*l))) := by
      calc _ ≤ C*Real.exp (-(κ*((L:ℝ)/4-2*l)))*b^2 := by gcongr
        _ = _ := by ring
    have k₄ : C*Real.exp (-(κ*(|(z:ℝ)-x|-2*l)))*b^2 ≤ C*b^2*Real.exp (-(κ*((L:ℝ)/4-2*l))) := by
      calc _ ≤ C*Real.exp (-(κ*((L:ℝ)/4-2*l)))*b^2 := by gcongr
        _ = _ := by ring
    rw [sym_apply,gibbs_smul,gibbs_add,norm_mul]
    have := norm_add_le (gibbs (fieldEnergy η β ψ n) 1 (A x*spinAt (D e) n z)) (gibbs (fieldEnergy η β ψ n) 1 (spinAt (D e) n z*A x))
    norm_num
    linarith
  refine (norm_sum_le_of_le _ h₂).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have h₃ : (((box n).filter (fun z => ¬|z-x| < L)).card:ℝ) ≤ n+3 := by
    have := card_filter_le (box n) (fun z => ¬|z-x| < L)
    rw [box_card] at this
    exact_mod_cast this
  refine (mul_le_mul_of_nonneg_right h₃ (by positivity)).trans (le_of_eq ?_)
  unfold tail
  field_simp

/-- Constants that serve all open chains. -/
theorem Charges.uniform (h : Charges η β ψ D) (hZ : Conserved η D c Z U m) (G : GibbsLimit η β ψ) : ∃ C κ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, Rates (fieldEnergy η β ψ n) 1 C κ ∧ ∀ L R : ℕ, 8*(w+w'+3) < L → 200*L ≤ R →
    Balance (fieldEnergy η β ψ n) 1 κ (w+w'+3) L R (fun i => spinAt (D i) n) (fun i => placeAt (η.jcur2 (D i)) n) (fun i e => (covariance₀ G (D i) (D e):ℂ)) K := by
  obtain ⟨C,κ,hC,hκ,hr⟩ := rates_exist η β h.field
  choose A κs hA hκs hs using fun p : ι × ι => static_bulk G (h.herm p.1) (h.herm p.2) (h.zero p.1)
  let κ₁ := (1+∑ p, (κs p)⁻¹)⁻¹
  have hsum : 0 ≤ ∑ p, (κs p)⁻¹ := sum_nonneg fun p _ => (inv_pos.mpr (hκs p)).le
  have h₁ : 0 < κ₁ := by positivity
  have h₂ (p : ι × ι) : κ₁ ≤ κs p := inv_le_of_inv_le₀ (hκs p) ((single_le_sum (f:=fun p => (κs p)⁻¹) (fun p _ => (inv_pos.mpr (hκs p)).le) (mem_univ p)).trans (by linarith))
  let κ' := min κ κ₁
  have hκ' : 0 < κ' := lt_min hκ h₁
  let b := scaleOf η D c Z U
  obtain ⟨hb,hb',-⟩ := scaleOf_bounds η D c Z U
  have hK : 0 ≤ ∑ p, A p := sum_nonneg fun p _ => hA p
  have hS : 0 ≤ ∑ p : ι × ι, |covariance₀ G (D p.1) (D p.2)| := sum_nonneg fun _ _ => abs_nonneg _
  have hCb : 0 ≤ C*b^2 := by positivity
  refine ⟨C,κ',C*b^2+∑ p, A p+∑ p : ι × ι, |covariance₀ G (D p.1) (D p.2)|,by positivity,fun n => ?_⟩
  have hR := (hr n).slower hκ' (min_le_left _ _)
  have hP := h.pairing hZ n
  refine ⟨hR,fun L R hL hLR => ⟨fun i e x _ _ => ?_,fun i e x _ _ => ?_,fun i e x hx hx' => ?_,fun i e => ?_⟩⟩
  · refine (neutral_bulk hR e (fun x => gibbs_neutral h i e x) (by linarith) (hP.current i) (hP.spin e) hL x).trans ?_
    have := tail_pos κ' (w+w'+3) n L
    gcongr
    linarith
  · refine (neutral_bulk hR e (fun x => gibbs_neutral h i e (x-1)) (by linarith) (hP.shifted i) (hP.spin e) hL x).trans ?_
    have := tail_pos κ' (w+w'+3) n L
    gcongr
    linarith
  · refine (hs (i,e) n L x (by omega) (by omega)).trans ?_
    have hL' : (0:ℝ) ≤ L := Nat.cast_nonneg L
    have k₁ : A (i,e) ≤ C*b^2+∑ p, A p+∑ p : ι × ι, |covariance₀ G (D p.1) (D p.2)| := by
      have := single_le_sum (f:=A) (fun p _ => hA p) (mem_univ (i,e))
      linarith
    have k₂ : Real.exp (-(κs (i,e)*L)) ≤ tail κ' (w+w'+3) n L/(n+3)^2 := by
      have e₁ : Real.exp (-(κs (i,e)*L)) ≤ Real.exp (-(κ'*((L:ℝ)/4-2*(w+w'+3:ℕ)))) := by
        refine Real.exp_le_exp.mpr (neg_le_neg ?_)
        have hw : (0:ℝ) ≤ ((w+w'+3:ℕ):ℝ) := Nat.cast_nonneg _
        calc _ ≤ κ'*L := mul_le_mul_of_nonneg_left (by linarith) hκ'.le
          _ ≤ _ := mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (h₂ (i,e))) hL'
      refine e₁.trans ?_
      unfold tail
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [show (0:ℝ) ≤ n from Nat.cast_nonneg n]) (by norm_num)) (Real.exp_pos _).le
    rw [mul_div_assoc]
    exact mul_le_mul k₁ k₂ (Real.exp_pos _).le (by positivity)
  · rw [Complex.norm_real,Real.norm_eq_abs]
    have := single_le_sum (f:=fun p : ι × ι => |covariance₀ G (D p.1) (D p.2)|) (fun _ _ => abs_nonneg _) (mem_univ (i,e))
    linarith

end Kpz.ThermalOrder
