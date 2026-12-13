module

public import Monitored.Cascade

/-!
# Newly open bridges and a lower bound for crossing

First sample the short-bond graph. The useful new bonds are those
which individually bridge its two boundary clusters. The number
of these bonds which open is a sum of independent indicators.
The result uses only the first two moments of their total intensity
in the short graph.
-/

@[expose] public section
noncomputable section
open Finset

namespace Monitored.Bonds

variable {E : Type*} [Fintype E] [DecidableEq E] (P : Bonds E)

theorem refresh_one {S : Sample E → E → Prop}
    (st : ∀ x y, S (keep (S x) x y) = S x) (f : Sample E → ℝ) :
    P.avg f = P.avg fun x => P.avg fun y => f (keep (S x) x y) := by
  have h := P.refresh_avg st (fun z => f z.1)
  simpa only [avg_const] using h.symm

theorem cauchy_event (A : Sample E → Prop) (f : Sample E → ℝ) (h : ∀ x, ¬A x → f x = 0) :
    P.avg f ^ 2 ≤ P.prob A * P.avg (fun x => f x ^ 2) := by
  unfold prob avg
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => mul_nonneg (P.weight_nonneg _) (flag_nonneg _))
    (fun i _ => mul_nonneg (P.weight_nonneg _) (sq_nonneg _)) ?_
  intro i _
  dsimp only
  by_cases hi : A i
  · rw [flag_true hi]
    exact le_of_eq (by ring)
  · simp [h i hi]

def count (S : E → Prop) (x : Sample E) : ℝ :=
  ∑ e, flag (S e) * flag (x e = true)

def intensity (S : E → Prop) : ℝ := ∑ e, flag (S e) * P.p e

theorem avg_count (S : E → Prop) : P.avg (count S) = P.intensity S := by
  unfold count intensity
  rw [P.avg_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [avg_const_mul]
  exact congrArg (flag (S e) * ·) (P.marginal e)

theorem pair_occupancy (e j : E) :
    P.avg (fun x => flag (x e = true) * flag (x j = true)) ≤
      P.p e * P.p j + if e = j then P.p e else 0 := by
  by_cases h : e = j
  · subst j
    simp only [← sq, flag_sq, ite_true]
    exact (P.marginal e).trans_le (le_add_of_nonneg_left (sq_nonneg _))
  rw [ite_eq_right h, add_zero, P.independent_bit j (fun x => flag (x e = true))]
  · exact le_of_eq (congrArg (· * P.p j) (P.marginal e))
  · intro x y he
    rw [he e h]

theorem avg_count_sq (S : E → Prop) :
    P.avg (fun x => count S x ^ 2) ≤ P.intensity S ^ 2 + P.intensity S := by
  simp only [count, intensity, sq, sum_mul_sum]
  rw [P.avg_sum, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have he : flag (S e) * P.p e =
      ∑ j, if e = j then flag (S e) * P.p e else 0 := by simp
  conv_rhs => arg 2; rw [he]
  rw [P.avg_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  simp_rw [mul_mul_mul_comm (flag (S e)) _ (flag (S j)), avg_const_mul]
  refine (mul_le_mul_of_nonneg_left (P.pair_occupancy e j)
    (mul_nonneg (flag_nonneg _) (flag_nonneg _))).trans_eq ?_
  rw [mul_add]
  by_cases h : e = j
  · subst j
    simp [← sq, flag_sq]
  · simp [h]

/-- Conditioning on the short configuration is implemented by
exchanging all untested bonds with a second independent sample. -/
theorem bridge_second_moment (J : E → Prop) (S : Sample E → E → Prop)
    (stable : ∀ x y, S (keep (fun e => ¬J e) x y) = S x)
    (hl : ∀ x e, S x e → J e)
    (A : Sample E → Prop) (h : ∀ x e, S x e → x e = true → A x) :
    let L := fun x => P.intensity (S x)
    P.avg L ^ 2 ≤ P.prob A * (P.avg (fun x => L x ^ 2) + P.avg L) := by
  let f := fun x => count (S x) x
  have hf (x y : Sample E) : f (keep (fun e => ¬J e) x y) = count (S x) y := by
    unfold f
    rw [stable]
    refine sum_congr rfl fun e _ => ?_
    by_cases h' : S x e
    · rw [keep_of_not (S := fun e => ¬J e) (e := e) _ _ (not_not.mpr (hl x e h'))]
    · simp [flag_false h']
  have he : P.avg f = P.avg fun x => P.intensity (S x) := by
    rw [P.refresh_one (S := fun _ e => ¬J e) (fun _ _ => rfl) f]
    simp only [hf]
    exact congrArg P.avg (funext fun x => P.avg_count (S x))
  have h₂ : P.avg (fun x => f x ^ 2) ≤
      P.avg (fun x => P.intensity (S x) ^ 2) + P.avg (fun x => P.intensity (S x)) := by
    rw [← P.avg_add, P.refresh_one (S := fun _ e => ¬J e) (fun _ _ => rfl)
      (fun x => f x ^ 2)]
    apply P.avg_mono
    intro x
    simp only [hf]
    exact P.avg_count_sq _
  have hz (x : Sample E) (hx : ¬A x) : f x = 0 := by
    apply sum_eq_zero
    intro e _
    by_cases hs : S x e
    · rw [flag_false (mt (h x e hs) hx), mul_zero]
    · rw [flag_false hs, zero_mul]
  have hb := P.cauchy_event A f hz
  rw [he] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left h₂ (P.prob_nonneg _))

theorem second_lower {x y m m₂ c C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : 0 < c) (hC : 0 < C)
    (hb : m^2 ≤ y * (m₂ + m))
    (h₁ : c * x ≤ m) (h₂ : m ≤ C * x) (h₃ : m₂ ≤ C * x^2) :
    c^2 / (2*C) * min 1 x ≤ y := by
  have hh : c^2 * x^2 ≤ y * (C * x^2 + C * x) := by
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (mul_nonneg hc.le hx) h₁ 2).trans
      (hb.trans (mul_le_mul_of_nonneg_left (add_le_add h₃ h₂) hy))
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  rcases eq_or_lt_of_le hx with rfl | h
  · simp only [min_eq_right zero_le_one, mul_zero]
    positivity
  rcases le_total x 1 with h' | h'
  · rw [min_eq_right h']
    apply le_of_mul_le_mul_right _ h
    have hxx : C * x^2 ≤ C * x := mul_le_mul_of_nonneg_left (by nlinarith) hC.le
    nlinarith only [hh.trans (mul_le_mul_of_nonneg_left (add_le_add_left hxx _) hy)]
  · rw [min_eq_left h']
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos h)
    have hxx : C * x ≤ C * x^2 := mul_le_mul_of_nonneg_left (by nlinarith) hC.le
    nlinarith only [hh.trans (mul_le_mul_of_nonneg_left (add_le_add_right hxx _) hy)]

end Monitored.Bonds

namespace Monitored.Wiring

open Monitored.Bonds

variable {V E : Type*} (G : Wiring V E) (J T : E → Prop) (A B : Set V)

/-- Any chosen test family T can be used, with the endpoint order
specified by the two maps of the wiring. -/
def candidate (x : Sample E) (e : E) : Prop :=
  T e ∧ J e ∧ ¬G.Cross (short J x) A B ∧
    G.Reach (short J x) A (G.a e) ∧ G.Cross (short J x) {G.b e} B

theorem candidate_fixed (x y : Sample E) :
    G.candidate J T A B (keep (fun e => ¬J e) x y) = G.candidate J T A B x := by
  have h : short J (keep (fun e => ¬J e) x y) = short J x := by
    funext e
    by_cases he : J e <;> simp [short, keep, he]
  funext e
  unfold candidate
  rw [h]

variable [Fintype E] [DecidableEq E] (P : Bonds E)

def bridgeMass (x : Sample E) := P.intensity (G.candidate J T A B x)

theorem gain_second :
    let L := G.bridgeMass J T A B P
    P.avg L ^ 2 ≤ G.gain P J A B * (P.avg (fun x => L x ^ 2) + P.avg L) := by
  rw [G.gain_eq]
  refine P.bridge_second_moment J (G.candidate J T A B) (G.candidate_fixed J T A B)
    (fun _ _ h => h.2.1) _ ?_
  rintro x e ⟨_, _, hn, ha, hb⟩ ho
  exact ⟨G.single_jump J A B x (e, true) ha hb ho, hn⟩

theorem gain_lower {x c C : ℝ} (hx : 0 ≤ x) (hc : 0 < c) (hC : 0 < C)
    (h₁ : c * x ≤ P.avg (G.bridgeMass J T A B P))
    (h₂ : P.avg (G.bridgeMass J T A B P) ≤ C * x)
    (h₃ : P.avg (fun z => G.bridgeMass J T A B P z ^ 2) ≤ C * x ^ 2) :
    c ^ 2 / (2*C) * min 1 x ≤ G.gain P J A B :=
  second_lower hx (G.gain_nonneg P J A B) hc hC (G.gain_second J T A B P) h₁ h₂ h₃

end Monitored.Wiring
