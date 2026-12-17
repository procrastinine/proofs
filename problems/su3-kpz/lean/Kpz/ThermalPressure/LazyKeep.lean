import Kpz.ThermalPressure.LazyPolynomial

/-!
# Choosing the retained length on the logarithmic scale
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open scoped InnerProductSpace

namespace HalfLine
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

variable {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d} {T : Train η R}

open Joint Real Kpz.Profile.Cut

variable {x y : G.form.H} {P D K L M H U : ℝ}


lemma Relaxed.bigger (h : Relaxed G x M D)
    (hM : 0 ≤ M) (hm : M ≤ P) (hD : 1 ≤ D) (hd : D ≤ H) :
    Relaxed G x P H := by
  intro j y hy
  have hh : 0 < D := by linarith
  have hg : 0 ≤ decay D := by linarith [decay_ge hD]
  have hf : decay D ≤ decay H := by
    unfold decay
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) 1
  refine (h j y hy).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact mul_le_mul (pow_le_pow_left₀ hg hf _) hm hM (pow_nonneg (hg.trans hf) _)

/-- The estimates for one primitive before taking a finite difference.
The time scale on the right is the square of the displayed argument. -/
structure WeakCut (G : GibbsLimit η β) (x : G.form.H) (U C : ℝ) : Prop where
  left : x ∈ leftSpace G
  weak : ∀ {L : ℝ}, 1 ≤ L → C*U ≤ L →
    Relaxed G x (C*U) (C*(1+log L)*U)

def keep (L : ℝ) := ⌈log L / log 2⌉₊ + 1

lemma retained (hL : 1 ≤ L) :
    L ≤ 2^keep L ∧ (keep L:ℝ)+1 ≤ (3+(log 2)⁻¹)*(1+log L) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₀ := Real.log_nonneg hL
  have hl : 0 < L := by linarith
  constructor
  · rw [← log_le_log_iff hl (by positivity),log_pow,← div_le_iff₀ h₂]
    exact (Nat.le_ceil _).trans (by unfold keep; push_cast; linarith)
  · have hh := Nat.ceil_lt_add_one (div_nonneg h₀ h₂.le)
    unfold keep
    push_cast
    rw [div_eq_mul_inv] at hh ⊢
    nlinarith [inv_pos.mpr h₂]

variable {B C : ℝ}

def price (η : Bond d) (β B : ℝ) :=
  1 + splitCost η β B + 32*loss η β B*peelCost η β B + loss η β B*(3+(log 2)⁻¹)

lemma price_large (η : Bond d) (β B : ℝ) :
    1 ≤ price η β B ∧ splitCost η β B ≤ price η β B ∧
    32*loss η β B*peelCost η β B ≤ price η β B ∧
    loss η β B*(3+(log 2)⁻¹) ≤ price η β B := by
  have hs := splitCost_pos η β B
  have hp := peel_pos η β B
  have hlo : 0 < loss η β B := lt_of_lt_of_le zero_lt_one (loss_ge _ _ _)
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₁ : 0 ≤ 32*loss η β B*peelCost η β B := by positivity
  have h₂' : 0 ≤ loss η β B*(3+(log 2)⁻¹) := by positivity
  unfold price
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

open Kpz.Profile (normalizedHS normalizedHS_nonneg)

variable {N : ℕ} {A : Fin N → Matrix α α ℂ} {P' : Fin N → One d} {Q : Mat α}

/-- A weak limit tested only on left observables is sufficient.
The constant multiplying the spatial scale is independent of the
dimension of the register. -/
theorem AdjointGap.weakCut (hg : AdjointGap R A D) (h : T.FixedEnds)
    (hc : ConservedRotations η R P' A) (hQ : Q ∈ Submodule.span ℂ (Set.range A))
    (hw : ∀ w ∈ leftLocal d, Tested T G (Train.register d Q) x w)
    (hx : x ∈ leftSpace G) (hB : T.B ≤ B) (hd : 1 ≤ D)
    (hD : D ≤ C*U) (hm : normalizedHS Q ≤ C*U) :
    WeakCut G x U (price η β B*C) := by
  refine ⟨hx,fun {L} hL hl => ?_⟩
  obtain ⟨hlp,hs,he,hg'⟩ := price_large η β B
  have hp := peel_pos η β B
  have hlo := loss_ge η β B
  have hl₀ : 0 < loss η β B := lt_of_lt_of_le zero_lt_one hlo
  have hcu : 0 ≤ C*U := le_trans zero_le_one (hd.trans hD)
  obtain ⟨hk,hr⟩ := retained hL
  have ht : loss η β B * D * tailRate η β B (keep L) ≤ 1/8 := by
    rw [tailRate,one_div,inv_pow,← div_eq_mul_inv,← mul_div_assoc,div_le_div_iff₀
      (by positivity) (by norm_num)]
    rw [mul_assoc (price η β B)] at hl
    have hq := (mul_le_mul he hD (by linarith) (by linarith : 0 ≤ price η β B)).trans (hl.trans hk)
    linarith only [hq]
  have hm' : 1 ≤ keep L := Nat.succ_pos _
  have hd' : 0 ≤ D := le_trans zero_le_one hd
  have hl' : 0 ≤ 1+log L := by linarith [Real.log_nonneg hL]
  refine (hg.relaxation h hc hQ hw hB hd hm' ht).bigger
    (mul_nonneg (splitCost_pos _ _ _).le (normalizedHS_nonneg _)) ?_
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hlo hd)
      (by simp)) ?_
  · rw [mul_assoc (price η β B)]
    exact mul_le_mul hs hm (normalizedHS_nonneg _) (by linarith [splitCost_pos η β B])
  · calc
      _ ≤ loss η β B * (C*U) * ((3+(log 2)⁻¹)*(1+log L)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hD hl₀.le) hr (by positivity) (by positivity)
      _ = loss η β B * (3+(log 2)⁻¹) * (C*U) * (1+log L) := by ring
      _ ≤ price η β B * (C*U) * (1+log L) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg' hcu) hl'
      _ = _ := by ring

end HalfLine

end Kpz.ThermalPressure
