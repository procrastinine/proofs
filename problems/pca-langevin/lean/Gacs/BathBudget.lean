import Gacs.CA

/-!
# How much can independent probes learn about a shared flag?

The permitted list of relative strengths through one bath component
can depend on the number of probes. Its total strength controls the
joint likelihood ratio, even if the strengths are all different.
-/

open Finset Filter
noncomputable section
namespace Gacs.Bath

/-- The permitted profiles are normalized to at most one at each entry. -/
structure Profiles where
  allowed : ∀ n : ℕ, Set (Fin n → ℝ)
  nn : ∀ {n} {x}, x ∈ allowed n → ∀ i, 0 ≤ x i
  le : ∀ {n} {x}, x ∈ allowed n → ∀ i, x i ≤ 1

def Profiles.Summable (B : Profiles) :=
  ∃ D : ℝ, ∀ n, ∀ x ∈ B.allowed n, (∑ i, x i) ≤ D

theorem probe_lower {I : Type*} (s : Finset I) {x : I → ℝ} {c : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hc : 0 ≤ c) :
    1 + c * ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + c * x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by have := hx i; positivity))
    nlinarith [mul_nonneg (mul_nonneg hc (hx i)) (mul_nonneg hc
      (sum_nonneg (s := s) fun j _ => hx j))]

theorem Profiles.ratio {B : Profiles} (h : ¬B.Summable)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {L : ℝ → ℝ}
    (hl : ∀ b, 0 ≤ b → b ≤ a → 1 + c*b ≤ L b) (D : ℝ) :
    ∃ n, ∃ x ∈ B.allowed n, D < ∏ i, L (a * x i) := by
  unfold Summable at h
  push Not at h
  obtain ⟨n,x,hx,hD⟩ := h (D / (c*a))
  have hp := (div_lt_iff₀ (mul_pos hc ha)).mp hD
  refine ⟨n,x,hx, (lt_of_lt_of_le ?_ (probe_lower univ (B.nn hx)
    (mul_pos hc ha).le)).trans_le ?_⟩
  · linarith
  refine prod_le_prod₀ (fun i _ => by have := B.nn hx i; positivity) ?_
  intro i _
  rw [mul_assoc]
  exact hl _ (mul_nonneg ha.le (B.nn hx i)) (mul_le_of_le_one_right ha.le (B.le hx i))

/-- If the totals are unbounded, observing one prescribed string can
make the posterior of a flag arbitrarily close to one. The two weights
`s` and `d` can already include any preliminary conditioning. -/
theorem Profiles.posterior {B : Profiles} (h : ¬B.Summable)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {L : ℝ → ℝ}
    (hl : ∀ b, 0 ≤ b → b ≤ a → 1 + c*b ≤ L b)
    {s d e : ℝ} (hs : 0 < s) (hd : 0 ≤ d) (he : 0 < e) :
    ∃ n, ∃ x ∈ B.allowed n,
      let r := s * ∏ i, L (a * x i)
      0 < d+r ∧ 1-e < r/(d+r) := by
  obtain ⟨n,x,hx,hr⟩ := ratio h ha hc hl (d / (e*s))
  refine ⟨n,x,hx,?_⟩
  dsimp only
  have hb := (div_lt_iff₀ (mul_pos he hs)).mp hr
  have hr' := lt_of_le_of_lt (div_nonneg hd (mul_pos he hs).le) hr
  have hp := add_pos_of_nonneg_of_pos hd (mul_pos hs hr')
  exact ⟨hp, (lt_div_iff₀ hp).mpr (by nlinarith [mul_nonneg he.le hd])⟩

def lp (p : ℝ) : Profiles where
  allowed _ := {x | (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1) ∧ (∑ i, (x i)^p) ≤ 1}
  nn h := h.1
  le h := h.2.1

theorem lp_unbounded {p : ℝ} (hp : 1 < p) : ¬(lp p).Summable := by
  rintro ⟨D,h⟩
  let d := |D|+1
  have hd : 0 < d := by unfold d; positivity
  have h₁ : ∀ᶠ n : ℕ in atTop, d ≤ (n : ℝ) := tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop d)
  have h₂ : ∀ᶠ n : ℕ in atTop, d^p ≤ (n : ℝ)^(p-1) :=
    ((tendsto_rpow_atTop (sub_pos.mpr hp)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (d^p))
  obtain ⟨n,hn,hb⟩ := (h₁.and h₂).exists
  have hn' := hd.trans_le hn
  have hx : (fun _ : Fin n => d/n) ∈ (lp p).allowed n := by
    refine ⟨fun _ => div_nonneg hd.le hn'.le,fun _ => (div_le_one hn').mpr hn,?_⟩
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Real.div_rpow hd.le hn'.le, ← mul_div_assoc]
    rw [Real.rpow_sub_one hn'.ne'] at hb
    have h₃ := (le_div_iff₀ hn').mp hb
    rw [mul_comm] at h₃
    exact (div_le_one (Real.rpow_pos_of_pos hn' p)).mpr h₃
  have hf := h n _ hx
  simp only [sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hn'.ne'] at hf
  unfold d at hf
  linarith [le_abs_self D]

end Gacs.Bath
