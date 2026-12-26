import Kpz.ThermalOrder.Window

/-!
# The parts with a distant third charge

These parts contain a local operator and ordered pairs, and the cutoff of the third charge has been differentiated.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.ThermalState Kpz.ThermalTransport
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ} [NeZero d] {H : Obs d (n+1)} {β C κ : ℝ} {l L R : ℕ} {b Φ Δ : ℝ} {F : ℤ → ℂ} {J : Type} [Fintype J]

/-- A local operator plus a combination of ordered pairs. -/
def mixed (c : J → ℂ) (u : ℤ → Obs d (n+1)) (a : ℤ → ℂ) (A B : J → ℤ → Obs d (n+1)) (x : ℤ) : Obs d (n+1) := u x+∑ i, c i•row a (A i) (B i) x

variable {c : J → ℂ} {u : ℤ → Obs d (n+1)} {A B : J → ℤ → Obs d (n+1)} {D : ℤ → Obs d (n+1)}

omit [NeZero d] in
theorem mixed_near {q : ℕ} (hu : ∀ x : ℤ, Near l x (u x)) (hA : ∀ i, ∀ x : ℤ, Near l x (A i x)) (hB : ∀ i, ∀ x : ℤ, Near l x (B i x)) {a : ℤ → ℂ} (ha : ∀ r, a r ≠ 0 → |r| ≤ q) (x : ℤ) :
    Near ((l+q:ℕ):ℝ) x (mixed c u a A B x) :=
  ((hu x).mono (by push_cast; linarith [show (0:ℝ) ≤ q from Nat.cast_nonneg q])).add (Near.sum _ _ fun i _ => (row_near (hA i) (hB i) ha x).smul _)

omit [NeZero d] in
theorem mixed_norm {q : ℕ} (hb : 0 ≤ b) (hc : ∀ i, ‖c i‖ ≤ b) (hu : ∀ x, ‖u x‖ ≤ b) (hA : ∀ i x, ‖A i x‖ ≤ b) (hB : ∀ i x, ‖B i x‖ ≤ b) {a : ℤ → ℂ} (h₁ : ∀ r, ‖a r‖ ≤ 1)
    (ha : ∀ r, a r ≠ 0 → |r| ≤ q) (x : ℤ) : ‖mixed c u a A B x‖ ≤ b+Fintype.card J*((2*q+1)*b^3) := by
  refine (norm_add_le _ _).trans (add_le_add (hu x) ((norm_sum_le_of_le (n:=fun _ => (2*q+1)*b^3) _ fun i _ => ?_).trans_eq (by rw [sum_const,nsmul_eq_mul,card_univ])))
  rw [norm_smul]
  calc _ ≤ b*((2*q+1)*b^2) := mul_le_mul (hc i) (row_norm (hA i) (hB i) hb h₁ ha x) (norm_nonneg _) hb
    _ = _ := by ring

theorem mixed_centered (hH : Hᴴ = H) (a₁ a₂ : ℤ → ℂ) (x : ℤ) : centered H β (mixed c u (fun r => a₁ r+a₂ r) A B x) =
    centered H β (mixed c u a₁ A B x)+∑ i, c i•(row a₂ (A i) (B i) x-gibbs H β (row a₂ (A i) (B i) x)•1) := by
  have h : mixed c u (fun r => a₁ r+a₂ r) A B x = mixed c u a₁ A B x+∑ i, c i•row a₂ (A i) (B i) x := by
    simp only [mixed,row_add,smul_add,sum_add_distrib]
    rw [add_assoc]
  rw [h,centered,centered,gibbs_add,gibbs_sum]
  simp only [gibbs_smul,smul_sub,sum_sub_distrib,add_smul,sum_smul,smul_smul]
  abel

namespace Window

omit [Fintype J] in
/-- Long pairs and a distant charge. -/
theorem outer_pair (w : Window H β C κ l L R F Φ Δ) (hb : 1 ≤ b) {A B : ℤ → Obs d (n+1)} (hA : Field H β l b A) (hB : Field H β l b B) (hD : Field H β l b D) (a g : ℤ → ℂ) (ha₁ : ∀ r, ‖a r‖ ≤ 1)
    (ha : ∀ r, a r ≠ 0 → 18*L ≤ r ∧ r ≤ 2*R) (hg₁ : ∀ r, ‖g r‖ ≤ 1) (hg : ∀ r, g r ≠ 0 → 3*(R:ℤ) ≤ |r|) :
    deviation H β (∑ x ∈ box n, F x•sym (row a A B x-gibbs H β (row a A B x)•1) (around g D x)-cubic L F (fun r s => a r*g s) A B D) ≤ C*b^3*tail κ l n L := by
  have hH := w.rates.herm
  have hC := w.rates.one_le
  have hL := w.L_one
  have hw := w.wide
  have hlL := w.separate
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hl : 8*(l:ℝ) < L := by exact_mod_cast hlL
  have hl₀ : (0:ℝ) ≤ l := Nat.cast_nonneg l
  have hb₀ : 0 < b := by linarith
  have hqa (r : ℤ) (h : a r ≠ 0) : |r| = r := abs_of_nonneg (by have := ha r h; omega)
  have k := contract_bound (n:=n) (L:=L) w.rates hA hB hD hb (by omega) F a g 0 w.weight ha₁ hg₁ (fun r h => by rw [hqa r h]; have := ha r h; omega) (fun r h s hsr => by
      by_contra hne
      have h₁ := ha r h
      have h₂ := hg s hne
      rcases hsr with h₃ | h₃
      · omega
      · have h₄ : |s| ≤ |s-r|+|r| := by simpa using abs_add_le (s-r) r
        rw [hqa r h] at h₄
        omega) (S:=18*L) (by push_cast; linarith) (fun r h => by
      have h₁ := ha r h
      have : (18*L:ℤ) ≤ |r| := by rw [hqa r h]; omega
      exact_mod_cast this) (w.exponential_one (by push_cast; linarith) (by norm_num)) (α:=(2*(2*R:ℕ)+1)*1^2) (fun x => square_sum (n:=n) a (M:=2*R) ha₁ (fun r h => by
        rw [hqa r h]
        have := ha r h
        push_cast
        omega) x) (by positivity) w.total (τ:=C*b^2*Real.exp (-(κ*((L:ℝ)/4-2*l)))) (σ:=2*L*b^2) (by positivity) (by positivity)
      (fun x y h => w.pair_mean hA hB hb₀.le (by rw [hqa _ h]; have := ha _ h; omega)) (u:=0) (v:=0)
      (fun x _ => by rw [sub_zero]; exact (norm_gibbs_le _ _ _ hH).trans (merge_norm hb₀.le hA.norm hD.norm x))
      (fun x y _ _ => by rw [sub_zero]; exact (norm_gibbs_le _ _ _ hH).trans (merge_norm hb₀.le hB.norm hD.norm y))
  rw [zero_smul,sub_zero,norm_zero,zero_mul,zero_add] at k
  refine k.trans (le_of_eq ?_)
  unfold tail
  ring

omit [Fintype J] in
/-- A local operator and a distant charge. -/
theorem outer_local (w : Window H β C κ l L R F Φ Δ) (hb : 0 < b) {M : ℝ} (hM : 0 < M) {U : ℤ → Obs d (n+1)} (hU : Field H β (l+18*L) (M*L) U) (hD : Field H β l b D) (g : ℤ → ℂ)
    (hg₁ : ∀ r, ‖g r‖ ≤ (R:ℝ)⁻¹) (hg : ∀ r, g r ≠ 0 → 3*(R:ℤ) ≤ |r| ∧ |r| ≤ 4*R) :
    deviation H β (∑ x ∈ box n, F x•sym (U x) (around g D x)) ≤ 2400*C*M*b*(L^3*√(Φ/R)) := by
  have hC := w.rates.one_le
  have hL := w.L_one
  have hR := w.R_pos
  have hw := w.wide
  have hlL := w.separate
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hw' : 200*(L:ℝ) ≤ R := by exact_mod_cast hw
  have hl : 8*(l:ℝ) < L := by exact_mod_cast hlL
  have hl₀ : (0:ℝ) ≤ l := Nat.cast_nonneg l
  have k := far_pairs (n:=n) w.rates hU (hD.mono (l' := l+18*L) (Nat.le_add_right _ _) le_rfl) (by positivity) hb (S:=3*R) (by push_cast; linarith) F g
    (fun r h => by exact_mod_cast (hg r h).1) (w.exponential_one (by push_cast; linarith) (by norm_num)) (α:=9/R) (fun x => by
      refine (square_sum (n:=n) g (M:=4*R) hg₁ (fun r h => by have := hg r h; push_cast; omega) x).trans ?_
      push_cast
      rw [inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith) (by positivity) w.total
  refine k.trans ?_
  have h₁ : √(Φ*(9/R)) = 3*√(Φ/R) := by
    rw [show Φ*(9/(R:ℝ)) = 3^2*(Φ/R) by ring,Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]
  have h₂ : (((l+18*L:ℕ):ℝ)+1)^2 ≤ (20*L)^2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    push_cast
    linarith
  rw [h₁]
  calc _ ≤ 2*C*(20*L)^2*(M*L*b)*(3*√(Φ/R)) := by gcongr
    _ = _ := by ring

omit [NeZero d] in
/-- The short and the long part of the cutoff. -/
theorem cutoff_parts (R L : ℕ) : ((∀ r, shortPart (18*L) (positive (cutoff R R)) r ≠ 0 → |r| ≤ (18*L:ℕ)) ∧ ∀ r, ‖shortPart (18*L) (positive (cutoff R R)) r‖ ≤ 1) ∧
    (∀ r, longPart (18*L) (positive (cutoff R R)) r ≠ 0 → 18*(L:ℤ) ≤ r ∧ r ≤ 2*R) ∧ ∀ r, ‖longPart (18*L) (positive (cutoff R R)) r‖ ≤ 1 := by
  have hs (r : ℤ) (h : shortPart (18*L) (positive (cutoff R R)) r ≠ 0) : |r| ≤ (18*L:ℕ) := by
    have h₁ : r < (18*L:ℕ) := by
      by_contra hc
      exact h (ite_eq_right hc)
    rw [shortPart,ite_eq_left h₁] at h
    have := positive_support h
    rw [abs_of_nonneg (by omega)]
    omega
  have hs₁ (r : ℤ) : ‖shortPart (18*L) (positive (cutoff R R)) r‖ ≤ 1 := by
    unfold shortPart
    split
    · exact positive_norm R R r
    · rw [norm_zero]
      exact zero_le_one
  have hq (r : ℤ) (h : longPart (18*L) (positive (cutoff R R)) r ≠ 0) : 18*(L:ℤ) ≤ r ∧ r ≤ 2*R := by
    have h₁ : (18*L:ℕ) ≤ r := by
      by_contra hc
      exact h (ite_eq_right hc)
    rw [longPart,ite_eq_left h₁] at h
    have := positive_support h
    push_cast at h₁
    exact ⟨h₁,by omega⟩
  have hq₁ (r : ℤ) : ‖longPart (18*L) (positive (cutoff R R)) r‖ ≤ 1 := by
    unfold longPart
    split
    · exact positive_norm R R r
    · rw [norm_zero]
      exact zero_le_one
  exact ⟨⟨hs,hs₁⟩,hq,hq₁⟩

/-- A local operator plus pairs of small separation. -/
theorem short_field (w : Window H β C κ l L R F Φ Δ) (hb : 1 ≤ b) (hc : ∀ i, ‖c i‖ ≤ b) (hu : ∀ x : ℤ, Near l x (u x)) (hu' : ∀ x, ‖u x‖ ≤ b) (hA : ∀ i, Field H β l b (A i)) (hB : ∀ i, Field H β l b (B i)) :
    Field H β (l+18*L) ((2+74*Fintype.card J)*b^3*L) fun x => centered H β (mixed c u (shortPart (18*L) (positive (cutoff R R))) A B x) := by
  have hH := w.rates.herm
  have hL := w.L_one
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hb₀ : 0 < b := by linarith
  obtain ⟨⟨hs,hs₁⟩,-⟩ := cutoff_parts R L
  refine ⟨fun x => (mixed_near hu (fun i => (hA i).near) (fun i => (hB i).near) hs x).centered H β,fun x => ?_,fun x => centered_mean hH _⟩
  refine (centered_norm hH _).trans ?_
  have k := mixed_norm (u:=u) (A:=A) (B:=B) hb₀.le hc hu' (fun i => (hA i).norm) (fun i => (hB i).norm) hs₁ hs x
  have k₁ : b ≤ b^3*L := (le_self_pow₀ hb (by norm_num)).trans (le_mul_of_one_le_right (by positivity) hL')
  have k₂ : (2*((18*L:ℕ):ℝ)+1)*b^3 ≤ 37*(b^3*L) := by
    push_cast
    nlinarith [pow_pos hb₀ 3]
  have k₃ : (Fintype.card J:ℝ)*((2*((18*L:ℕ):ℝ)+1)*b^3) ≤ Fintype.card J*(37*(b^3*L)) := mul_le_mul_of_nonneg_left k₂ (Nat.cast_nonneg _)
  calc _ ≤ 2*(b+Fintype.card J*((2*((18*L:ℕ):ℝ)+1)*b^3)) := mul_le_mul_of_nonneg_left k (by norm_num)
    _ ≤ 2*(b^3*L+Fintype.card J*(37*(b^3*L))) := by linarith
    _ = _ := by ring

/-- A local operator plus ordered pairs, times a distant charge. -/
theorem outer (w : Window H β C κ l L R F Φ Δ) (hb : 1 ≤ b) (hc : ∀ i, ‖c i‖ ≤ b) (hu : ∀ x : ℤ, Near l x (u x)) (hu' : ∀ x, ‖u x‖ ≤ b) (hA : ∀ i, Field H β l b (A i))
    (hB : ∀ i, Field H β l b (B i)) (hD : Field H β l b D) :
    deviation H β (∑ x ∈ box n, F x•sym (centered H β (mixed c u (positive (cutoff R R)) A B x)) (around (change (cutoff R (3*R))) D x)-
      ∑ i, c i•cubic L F (fun r s => longPart (18*L) (positive (cutoff R R)) r*change (cutoff R (3*R)) s) (A i) (B i) D) ≤
      (2400*C*(2+74*Fintype.card J)*b^4+Fintype.card J*(C*b^4))*(L^3*√(Φ/R)+tail κ l n L) := by
  have hH := w.rates.herm
  have hC := w.rates.one_le
  have hL := w.L_one
  have hR := w.R_pos
  have hw := w.wide
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hb₀ : 0 < b := by linarith
  have ht := tail_pos κ l n L
  obtain ⟨-,hq,hq₁⟩ := cutoff_parts R L
  have hg (r : ℤ) (h : change (cutoff R (3*R)) r ≠ 0) : 3*(R:ℤ) ≤ |r| ∧ |r| ≤ 4*R := by
    have := change_support hR h
    push_cast at this
    exact ⟨this.1,by omega⟩
  have hg₁ (r : ℤ) : ‖change (cutoff R (3*R)) r‖ ≤ 1 := (change_norm R (3*R) r).trans (inv_le_one_of_one_le₀ hR')
  have fU := w.short_field hb hc hu hu' hA hB
  have k₁ := w.outer_local hb₀ (by positivity) fU hD (change (cutoff R (3*R))) (change_norm R (3*R)) hg
  have k₂ (i : J) := w.outer_pair hb (hA i) (hB i) hD (longPart (18*L) (positive (cutoff R R))) (change (cutoff R (3*R))) hq₁ hq hg₁ fun r h => (hg r h).1
  have he : ∑ x ∈ box n, F x•sym (centered H β (mixed c u (positive (cutoff R R)) A B x)) (around (change (cutoff R (3*R))) D x)-
      ∑ i, c i•cubic L F (fun r s => longPart (18*L) (positive (cutoff R R)) r*change (cutoff R (3*R)) s) (A i) (B i) D =
      ∑ x ∈ box n, F x•sym (centered H β (mixed c u (shortPart (18*L) (positive (cutoff R R))) A B x)) (around (change (cutoff R (3*R))) D x)+
      ∑ i, c i•(∑ x ∈ box n, F x•sym (row (longPart (18*L) (positive (cutoff R R))) (A i) (B i) x-gibbs H β (row (longPart (18*L) (positive (cutoff R R))) (A i) (B i) x)•1)
        (around (change (cutoff R (3*R))) D x)-cubic L F (fun r s => longPart (18*L) (positive (cutoff R R)) r*change (cutoff R (3*R)) s) (A i) (B i) D) := by
    have e (x : ℤ) := mixed_centered (c:=c) (u:=u) (A:=A) (B:=B) (β:=β) hH (shortPart (18*L) (positive (cutoff R R))) (longPart (18*L) (positive (cutoff R R))) x
    simp only [← parts] at e
    have e' (x : ℤ) (G : Obs d (n+1)) : F x•sym (centered H β (mixed c u (positive (cutoff R R)) A B x)) G = F x•sym (centered H β (mixed c u (shortPart (18*L) (positive (cutoff R R))) A B x)) G+
        ∑ i, c i•(F x•sym (row (longPart (18*L) (positive (cutoff R R))) (A i) (B i) x-gibbs H β (row (longPart (18*L) (positive (cutoff R R))) (A i) (B i) x)•1) G) := by
      rw [e x,map_add,LinearMap.add_apply,map_sum,LinearMap.sum_apply,smul_add,smul_sum]
      refine congrArg₂ (·+·) rfl (sum_congr rfl fun i _ => ?_)
      rw [map_smul,LinearMap.smul_apply,smul_comm]
    rw [sum_congr rfl fun x _ => e' x _,sum_add_distrib,sum_comm,add_sub_assoc,← sum_sub_distrib]
    refine congrArg₂ (·+·) rfl (sum_congr rfl fun i _ => ?_)
    rw [← smul_sum,← smul_sub]
  rw [he]
  refine (deviation_sum _ _ _ _ hH).trans ((add_le_add k₁ ((dev_sum hH _ _).trans (sum_le_sum fun i _ => ?_))).trans (b:=2400*C*((2+74*Fintype.card J)*b^3)*b*(L^3*√(Φ/R))+∑ _i : J, b*(C*b^3*tail κ l n L)) ?_)
  · rw [dev_smul hH]
    exact mul_le_mul (hc i) (k₂ i) (dev_nonneg _ _ _) hb₀.le
  · rw [sum_const,card_univ,nsmul_eq_mul]
    have h₁ : 0 ≤ L^3*√(Φ/R) := by positivity
    have h₂ : 0 ≤ 2400*C*(2+74*Fintype.card J)*b^4 := by positivity
    have h₃ : 0 ≤ Fintype.card J*(C*b^4) := by positivity
    nlinarith [mul_nonneg h₂ ht.le,mul_nonneg h₃ h₁]

end Window
end Kpz.ThermalOrder
