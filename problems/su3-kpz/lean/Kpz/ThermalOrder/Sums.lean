import Kpz.ThermalOrder.Words
import Kpz.ThermalTransport.Compression

/-!
# Standard deviations of sums of local operators and of separated products

All constants are uniform in the length of an open chain. The coefficients are arbitrary, and the bounds are given by their Euclidean norm.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ} [NeZero d] {H : Obs d n} {β : ℝ}

omit [NeZero d] in
theorem dev_nonneg (H : Obs d n) (β : ℝ) (X : Obs d n) : 0 ≤ deviation H β X := Real.sqrt_nonneg _

theorem dev_smul (hH : Hᴴ = H) (z : ℂ) (X : Obs d n) : deviation H β (z•X) = ‖z‖*deviation H β X := by
  have he : centered H β (z•X) = z•centered H β X := by
    rw [centered,centered,gibbs_smul,smul_sub,smul_smul]
  rw [deviation_eq _ _ _ hH,deviation_eq _ _ _ hH,he,map_smul,norm_smul,mul_div_assoc]

theorem dev_zero (hH : Hᴴ = H) : deviation H β (0 : Obs d n) = 0 := by
  have h := dev_smul (β:=β) hH 0 (0 : Obs d n)
  rwa [zero_smul,norm_zero,zero_mul] at h

theorem dev_sum (hH : Hᴴ = H) {J : Type*} (s : Finset J) (f : J → Obs d n) : deviation H β (∑ j ∈ s, f j) ≤ ∑ j ∈ s, deviation H β (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty,dev_zero hH]
  | insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (deviation_sum _ _ _ _ hH).trans (add_le_add le_rfl ih)

theorem dev_sub (hH : Hᴴ = H) (X Y : Obs d n) : deviation H β (X-Y) ≤ deviation H β X+deviation H β Y := by
  have h := deviation_sum H β X ((-1:ℂ)•Y) hH
  rwa [dev_smul hH,norm_neg,norm_one,one_mul,neg_one_smul,← sub_eq_add_neg] at h

theorem dev_centered (hH : Hᴴ = H) (X : Obs d n) : deviation H β (centered H β X) = deviation H β X := deviation_scalar β hH X _

theorem centered_mean (hH : Hᴴ = H) (X : Obs d n) : gibbs H β (centered H β X) = 0 := by
  rw [centered,gibbs_sub,gibbs_smul,gibbs_one _ _ hH,mul_one,sub_self]

theorem centered_norm (hH : Hᴴ = H) (X : Obs d n) : ‖centered H β X‖ ≤ 2*‖X‖ := by
  rw [centered,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul,norm_one,mul_one]
  exact norm_gibbs_le _ _ _ hH

omit [NeZero d] in
theorem Near.centered {l x : ℝ} {X : Obs d n} (h : Near l x X) (H : Obs d n) (β : ℝ) : Near l x (centered H β X) := Avoid.centered h H β

/-- A family of local operators with mean zero and one norm bound. -/
structure Field (H : Obs d n) (β : ℝ) (l : ℕ) (b : ℝ) (A : ℤ → Obs d n) : Prop where
  near : ∀ x : ℤ, Near l x (A x)
  norm : ∀ x, ‖A x‖ ≤ b
  mean : ∀ x, gibbs H β (A x) = 0

omit [NeZero d] in
theorem Field.letter {l : ℕ} {b : ℝ} {A : ℤ → Obs d n} (h : Field H β l b A) (hb : 0 < b) : Letter H β l fun x => ((b⁻¹:ℝ):ℂ)•A x := by
  refine ⟨fun x => (h.near x).smul _,fun x => ?_,fun x => by rw [gibbs_smul,h.mean,mul_zero]⟩
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hb,mul_one]
  exact h.norm x

/-- Uniform bounds for sums over positions. -/
structure Rates (H : Obs d n) (β C κ : ℝ) : Prop where
  herm : Hᴴ = H
  one_le : 1 ≤ C
  pos : 0 < κ
  apart : Decorrelated H β C κ
  words : ∀ m : ℕ, 0 < m → m ≤ 3 → ∀ (l : ℕ) (G : Fin m → ℤ → Obs d n), (∀ i, Letter H β l (G i)) → ∀ (S : ℝ), 8*l < S → ∀ {J : Type} (s : Finset J) (P : J → Fin m → ℤ),
    Set.InjOn P s → (∀ j ∈ s, Spread S (P j)) → ∀ a : J → ℂ,
    deviation H β (∑ j ∈ s, a j•word G (P j)) ≤ C*(l+1)^m*√(1+s.card*Real.exp (-(κ*(S/4-2*l))))*√(∑ j ∈ s, ‖a j‖^2)

theorem rates_exist (η : Bond d) (β : ℝ) {ψ : Kpz.Yangian.One d} (hψ : Admissible η ψ) : ∃ C κ : ℝ, 1 ≤ C ∧ 0 < κ ∧ ∀ n : ℕ, Rates (fieldEnergy η β ψ n) 1 C κ := by
  obtain ⟨K,κ,hK,hκ,hd⟩ := decorrelation η β hψ
  obtain ⟨Θ₁,h₁,h₁'⟩ := decay_sum (show 0 < κ/(1:ℕ) by positivity)
  obtain ⟨Θ₂,h₂,h₂'⟩ := decay_sum (show 0 < κ/(2:ℕ) by positivity)
  obtain ⟨Θ₃,h₃,h₃'⟩ := decay_sum (show 0 < κ/(3:ℕ) by positivity)
  let Θ := Θ₁+Θ₂+Θ₃
  have hΘ : 1 ≤ Θ := by simp only [Θ]; linarith
  let C := 12*K*Θ^3
  have hC : 12*K ≤ C := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hΘ)
  refine ⟨C,κ,by linarith,hκ,fun n => ?_⟩
  have hH := hψ.exponent β n
  refine ⟨hH,by linarith,hκ,fun X Y a b hab hx hy => (hd n X Y a b hab hx hy).trans (by gcongr; linarith),?_⟩
  intro m hm hm' l G hG S hS J s P hP hs a
  have hΘm : ∀ (l : ℕ) (F : Finset ℤ) (p : ℤ), ∑ x ∈ F, decay (κ/m) l (p-x) ≤ Θ*(l+1) := by
    intro l F p
    have hl : (0:ℝ) ≤ l+1 := by positivity
    interval_cases m
    · exact (h₁' l F p).trans (mul_le_mul_of_nonneg_right (by simp only [Θ]; linarith) hl)
    · exact (h₂' l F p).trans (mul_le_mul_of_nonneg_right (by simp only [Θ]; linarith) hl)
    · exact (h₃' l F p).trans (mul_le_mul_of_nonneg_right (by simp only [Θ]; linarith) hl)
  have h := word_sum hK hκ hH (hd n) hG hS hm hΘm s P hP hs a
  refine (deviation_le _ _ _ hH).trans ?_
  let E := s.card*Real.exp (-(κ*(S/4-2*l)))
  have hE : 0 ≤ E := by positivity
  have hsum : 0 ≤ ∑ j ∈ s, ‖a j‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hl : (1:ℝ) ≤ (l:ℝ)+1 := by linarith [show (0:ℝ) ≤ l from Nat.cast_nonneg l]
  have hf : (m.factorial:ℝ) ≤ 6 := by interval_cases m <;> norm_num [Nat.factorial]
  have hp : (Θ*(l+1))^m ≤ Θ^3*((l+1)^m)^2 := by
    rw [mul_pow]
    refine mul_le_mul (pow_le_pow_right₀ hΘ hm') ?_ (by positivity) (by positivity)
    exact le_self_pow₀ (one_le_pow₀ hl) two_ne_zero
  have hq : 2*K*(E+m.factorial*(Θ*(l+1))^m) ≤ (C*(l+1)^m)^2*(1+E) := by
    have k₁ : m.factorial*(Θ*(l+1))^m ≤ 6*(Θ^3*((l+1)^m)^2) := mul_le_mul hf hp (by positivity) (by norm_num)
    have k₂ : 1 ≤ ((l:ℝ)+1)^m := one_le_pow₀ hl
    have k₃ : C ≤ C^2 := le_self_pow₀ (by linarith) two_ne_zero
    have k₄ : 2*K*E ≤ (C*(l+1)^m)^2*E := by
      refine mul_le_mul_of_nonneg_right ?_ hE
      rw [mul_pow]
      nlinarith [one_le_pow₀ k₂ (n:=2),sq_nonneg C]
    have k₅ : 2*K*(m.factorial*(Θ*(l+1))^m) ≤ (C*(l+1)^m)^2 := by
      refine (mul_le_mul_of_nonneg_left k₁ (by positivity)).trans ?_
      rw [mul_pow]
      calc _ = C*(((l:ℝ)+1)^m)^2 := by simp only [C]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right k₃ (by positivity)
    calc _ = 2*K*E+2*K*(m.factorial*(Θ*(l+1))^m) := by ring
      _ ≤ (C*(l+1)^m)^2*E+(C*(l+1)^m)^2 := add_le_add k₄ k₅
      _ = _ := by ring
  calc _ ≤ √((C*(l+1)^m)^2*(1+E)*∑ j ∈ s, ‖a j‖^2) := Real.sqrt_le_sqrt (h.trans (mul_le_mul_of_nonneg_right hq hsum))
    _ = _ := by rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]

namespace Rates
variable {C κ : ℝ} (h : Rates H β C κ)
include h

omit [NeZero d] in
/-- Sums of centred letters. -/
theorem letters {l : ℕ} {A : ℤ → Obs d n} (hA : Letter H β l A) (X : Finset ℤ) (a : ℤ → ℂ) : deviation H β (∑ x ∈ X, a x•A x) ≤ 2*C*(l+1)*√(∑ x ∈ X, ‖a x‖^2) := by
  have hκ := h.pos
  let S : ℝ := 8*l+1+4/κ*X.card
  have hc : (0:ℝ) ≤ X.card := Nat.cast_nonneg _
  have hS : 8*(l:ℝ) < S := by have : 0 ≤ 4/κ*X.card := by positivity
                              simp only [S]; linarith
  have hw := h.words 1 Nat.one_pos (by norm_num) l (fun _ => A) (fun _ => hA) S hS X (fun x _ => x) (fun a _ b _ e => congrFun e 0) (fun j _ i k hik => (hik (Subsingleton.elim i k)).elim) a
  have he : X.card*Real.exp (-(κ*(S/4-2*l))) ≤ 1 := by
    have h₁ : (X.card:ℝ) ≤ κ*(S/4-2*l) := by
      have : κ*(S/4-2*l) = κ/4+X.card := by simp only [S]; field_simp; ring
      rw [this]
      linarith
    calc _ ≤ Real.exp (κ*(S/4-2*l))*Real.exp (-(κ*(S/4-2*l))) := mul_le_mul_of_nonneg_right (h₁.trans ((lt_add_one _).le.trans (Real.add_one_le_exp _))) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hr : √(1+X.card*Real.exp (-(κ*(S/4-2*l)))) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have hword (x : ℤ) : word (fun _ : Fin 1 => A) (fun _ => x) = A x := by simp [word]
  simp only [hword,pow_one] at hw
  refine hw.trans ?_
  have := h.one_le
  calc _ ≤ C*(l+1)*2*√(∑ x ∈ X, ‖a x‖^2) := by gcongr
    _ = _ := by ring

/-- Sums of local operators whose means need not vanish. -/
theorem locals {l : ℕ} {A : ℤ → Obs d n} (hA : ∀ x : ℤ, Near l x (A x)) {b : ℝ} (hb : 0 < b) (hn : ∀ x, ‖A x‖ ≤ b) (X : Finset ℤ) (a : ℤ → ℂ) :
    deviation H β (∑ x ∈ X, a x•A x) ≤ 4*C*(l+1)*b*√(∑ x ∈ X, ‖a x‖^2) := by
  let A' : ℤ → Obs d n := fun x => (((2*b)⁻¹ : ℝ):ℂ)•centered H β (A x)
  have hA' : Letter H β l A' := by
    refine ⟨fun x => ((hA x).centered H β).smul _,fun x => ?_,fun x => by rw [gibbs_smul,centered_mean h.herm,mul_zero]⟩
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity),mul_one]
    exact (centered_norm h.herm _).trans (by linarith [hn x])
  have h₁ := h.letters hA' X a
  have he : ∑ x ∈ X, a x•A x = ((2*b:ℝ):ℂ)•∑ x ∈ X, a x•A' x+(∑ x ∈ X, a x*gibbs H β (A x))•1 := by
    have hb' : ((2*b:ℝ):ℂ)*(((2*b)⁻¹:ℝ):ℂ) = 1 := by rw [← Complex.ofReal_mul,mul_inv_cancel₀ (by positivity),Complex.ofReal_one]
    rw [smul_sum,sum_smul,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [A']
    rw [smul_comm (a x),smul_smul,hb',one_smul,centered,smul_sub,smul_smul,sub_add_cancel]
  have hs : deviation H β (∑ x ∈ X, a x•A x) = deviation H β (((2*b:ℝ):ℂ)•∑ x ∈ X, a x•A' x) := by
    have k := deviation_scalar β h.herm (∑ x ∈ X, a x•A x) (∑ x ∈ X, a x*gibbs H β (A x))
    rw [← k]
    congr 1
    rw [he,add_sub_cancel_right]
  rw [hs,dev_smul h.herm,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  calc _ ≤ 2*b*(2*C*(l+1)*√(∑ x ∈ X, ‖a x‖^2)) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = _ := by ring

theorem small {S : ℝ} {l c : ℕ} (hs : c*Real.exp (-(κ*(S/4-2*l))) ≤ 1) : √(1+c*Real.exp (-(κ*(S/4-2*l)))) ≤ 2 := by
  rw [Real.sqrt_le_left (by norm_num)]
  linarith

/-- Sums of products of two separated operators. -/
theorem pair {l : ℕ} {b₁ b₂ : ℝ} {A B : ℤ → Obs d n} (hA : Field H β l b₁ A) (hB : Field H β l b₂ B) (h₁ : 0 < b₁) (h₂ : 0 < b₂) {S : ℝ} (hS : 8*l < S)
    (s : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) (ha : ∀ p ∈ s, a p ≠ 0 → S ≤ |((p.1-p.2:ℤ):ℝ)|) (hs : s.card*Real.exp (-(κ*(S/4-2*l))) ≤ 1) :
    deviation H β (∑ p ∈ s, a p•(A p.1*B p.2)) ≤ 2*C*(l+1)^2*(b₁*b₂)*√(∑ p ∈ s, ‖a p‖^2) := by
  classical
  let t := s.filter fun p => a p ≠ 0
  let G : Fin 2 → ℤ → Obs d n := ![fun x => ((b₁⁻¹:ℝ):ℂ)•A x,fun x => ((b₂⁻¹:ℝ):ℂ)•B x]
  have hG : ∀ i, Letter H β l (G i) := by
    intro i
    fin_cases i
    · exact hA.letter h₁
    · exact hB.letter h₂
  have hw := h.words 2 (by norm_num) (by norm_num) l G hG S hS t (fun p => ![p.1,p.2]) (fun p _ q _ e => Prod.ext (congrFun e 0) (congrFun e 1)) (fun p hp i j hij => by
    have hp' := mem_filter.mp hp
    have k := ha p hp'.1 hp'.2
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact k
    · change S ≤ |((p.2-p.1:ℤ):ℝ)|
      rwa [← neg_sub p.1,Int.cast_neg,abs_neg]
    · exact absurd rfl hij) a
  have hc : (t.card:ℝ)*Real.exp (-(κ*(S/4-2*l))) ≤ 1 := (mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (Real.exp_pos _).le).trans hs
  have hk : ∑ p ∈ t, ‖a p‖^2 ≤ ∑ p ∈ s, ‖a p‖^2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have he : ∑ p ∈ s, a p•(A p.1*B p.2) = ((b₁*b₂:ℝ):ℂ)•∑ p ∈ t, a p•word G ![p.1,p.2] := by
    rw [smul_sum,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : a p = 0
    · simp [hp]
    · rw [ite_eq_left hp]
      have e : word G ![p.1,p.2] = (((b₁*b₂)⁻¹:ℝ):ℂ)•(A p.1*B p.2) := by
        simp only [word,List.finRange_succ,List.finRange_zero,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
        change ((b₁⁻¹:ℝ):ℂ)•A p.1*((b₂⁻¹:ℝ):ℂ)•B p.2 = _
        rw [smul_mul_smul_comm,← Complex.ofReal_mul,mul_inv]
      rw [e,smul_comm (a p),smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ (by positivity),Complex.ofReal_one,one_smul]
  rw [he,dev_smul h.herm,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hC := h.one_le
  calc _ ≤ b₁*b₂*(C*(l+1)^2*2*√(∑ p ∈ s, ‖a p‖^2)) := by
        refine mul_le_mul_of_nonneg_left (hw.trans ?_) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (h.small hc) (by positivity)) (Real.sqrt_le_sqrt hk) (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

/-- Sums of products of three separated operators. -/
theorem triple {l : ℕ} {b : ℝ} {A B D : ℤ → Obs d n} (hA : Field H β l b A) (hB : Field H β l b B) (hD : Field H β l b D) (hb : 0 < b) {S : ℝ} (hS : 8*l < S)
    (s : Finset (ℤ × ℤ × ℤ)) (a : ℤ × ℤ × ℤ → ℂ) (ha : ∀ p ∈ s, a p ≠ 0 → S ≤ |((p.1-p.2.1:ℤ):ℝ)| ∧ S ≤ |((p.1-p.2.2:ℤ):ℝ)| ∧ S ≤ |((p.2.1-p.2.2:ℤ):ℝ)|)
    (hs : s.card*Real.exp (-(κ*(S/4-2*l))) ≤ 1) :
    deviation H β (∑ p ∈ s, a p•(A p.1*B p.2.1*D p.2.2)) ≤ 2*C*(l+1)^3*b^3*√(∑ p ∈ s, ‖a p‖^2) := by
  classical
  let t := s.filter fun p => a p ≠ 0
  let G : Fin 3 → ℤ → Obs d n := ![fun x => ((b⁻¹:ℝ):ℂ)•A x,fun x => ((b⁻¹:ℝ):ℂ)•B x,fun x => ((b⁻¹:ℝ):ℂ)•D x]
  have hG : ∀ i, Letter H β l (G i) := by
    intro i
    fin_cases i
    · exact hA.letter hb
    · exact hB.letter hb
    · exact hD.letter hb
  have hw := h.words 3 (by norm_num) (by norm_num) l G hG S hS t (fun p => ![p.1,p.2.1,p.2.2]) (fun p _ q _ e => Prod.ext (congrFun e 0) (Prod.ext (congrFun e 1) (congrFun e 2)))
    (fun p hp i j hij => by
      have hp' := mem_filter.mp hp
      obtain ⟨k₁,k₂,k₃⟩ := ha p hp'.1 hp'.2
      have flip (x y : ℤ) (k : S ≤ |((x-y:ℤ):ℝ)|) : S ≤ |((y-x:ℤ):ℝ)| := by rwa [← neg_sub x,Int.cast_neg,abs_neg]
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact k₁
      · exact k₂
      · exact flip _ _ k₁
      · exact absurd rfl hij
      · exact k₃
      · exact flip _ _ k₂
      · exact flip _ _ k₃
      · exact absurd rfl hij) a
  have hc : (t.card:ℝ)*Real.exp (-(κ*(S/4-2*l))) ≤ 1 := (mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (Real.exp_pos _).le).trans hs
  have hk : ∑ p ∈ t, ‖a p‖^2 ≤ ∑ p ∈ s, ‖a p‖^2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have he : ∑ p ∈ s, a p•(A p.1*B p.2.1*D p.2.2) = ((b^3:ℝ):ℂ)•∑ p ∈ t, a p•word G ![p.1,p.2.1,p.2.2] := by
    rw [smul_sum,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : a p = 0
    · simp [hp]
    · rw [ite_eq_left hp]
      have e : word G ![p.1,p.2.1,p.2.2] = (((b^3)⁻¹:ℝ):ℂ)•(A p.1*B p.2.1*D p.2.2) := by
        simp only [word,List.finRange_succ,List.finRange_zero,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
        change ((b⁻¹:ℝ):ℂ)•A p.1*(((b⁻¹:ℝ):ℂ)•B p.2.1*((b⁻¹:ℝ):ℂ)•D p.2.2) = _
        rw [smul_mul_smul_comm,smul_mul_smul_comm,← Complex.ofReal_mul,← Complex.ofReal_mul,← Matrix.mul_assoc]
        congr 3
        rw [← inv_pow]
        ring
      rw [e,smul_comm (a p),smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ (by positivity),Complex.ofReal_one,one_smul]
  rw [he,dev_smul h.herm,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hC := h.one_le
  calc _ ≤ b^3*(C*(l+1)^3*2*√(∑ p ∈ s, ‖a p‖^2)) := by
        refine mul_le_mul_of_nonneg_left (hw.trans ?_) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (h.small hc) (by positivity)) (Real.sqrt_le_sqrt hk) (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

end Rates

theorem dev_norm {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : Hᴴ = H) (X : Matrix ι ι ℂ) : deviation H β X ≤ ‖X‖ := by
  refine (deviation_le _ _ _ hH).trans ?_
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _,(Complex.re_le_norm _).trans ((norm_gibbs_le _ _ _ hH).trans ((norm_mul_le _ _).trans ?_))⟩
  rw [Matrix.l2_opNorm_conjTranspose,sq]

end Kpz.ThermalOrder
