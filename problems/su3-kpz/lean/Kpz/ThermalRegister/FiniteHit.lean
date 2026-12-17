import Kpz.ThermalRegister.LogHit

/-!
# Absorption at individual widths from descending transitions

A superharmonic test built from the rank of a sector works for
any finite chain in which each nonscalar sector has one positive
transition to a sector of smaller rank. This is useful for the
finitely many widths preceding a uniform drift estimate.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d]

def Descends (Sec : LaxData.Sectors A.T) (R : Gate α d) : Prop :=
  ∃ r : Fin (Sec.k+1) → ℕ, r 0 = 0 ∧
    ∀ i, i ≠ 0 → ∃ j, r j < r i ∧ 0 < chain (A:=A) Sec R i j

lemma descends_of_smaller (w : Fin (Sec.k+1) → ℝ) (hw : ∀ i, w 0 ≤ w i)
    (h : ∀ i, i ≠ 0 → ∃ j, w j < w i ∧ 0 < chain (A:=A) Sec R i j) :
    Descends (A:=A) Sec R := by
  let f (i : Fin (Sec.k+1)) := univ.filter (fun j => w j < w i)
  refine ⟨fun i => (f i).card, ?_, ?_⟩
  · exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun j hj =>
      (not_lt.mpr (hw j)) (mem_filter.mp hj).2)
  intro i hi
  obtain ⟨j,hj,hp⟩ := h i hi
  refine ⟨j,card_lt_card ⟨?_,?_⟩,hp⟩
  · exact fun k hk => mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hk).2.trans hj)⟩
  intro hs
  exact (lt_irrefl (w j)) (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ j,hj⟩))).2

private lemma small_parameter {κ : Type} [Fintype κ] [Zero κ] {p : κ → κ → ℝ} {r : κ → ℕ}
    (h : ∀ i, i ≠ 0 → ∃ j, r j < r i ∧ 0 < p i j) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ i, i ≠ 0 → ∃ j, r j < r i ∧ 2*t ≤ p i j := by
  classical
  have hh (i : κ) : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
      (i ≠ 0 → ∃ j, r j < r i ∧ 2*a ≤ p i j) := by
    by_cases hi : i = 0
    · exact ⟨1,one_pos,le_rfl,fun hn => (hn hi).elim⟩
    obtain ⟨j,hj,hp⟩ := h i hi
    exact ⟨min 1 (p i j/2),by positivity,min_le_left ..,
      fun _ => ⟨j,hj,by linarith [min_le_right (1:ℝ) (p i j / 2)]⟩⟩
  choose a ha hb hc using hh
  obtain ⟨k,_,hk⟩ := exists_min_image univ a ⟨0,mem_univ _⟩
  refine ⟨a k,ha k,hb k,fun i hi => ?_⟩
  obtain ⟨j,hj,hp⟩ := hc i hi
  exact ⟨j,hj,le_trans (by gcongr; exact hk i (mem_univ i)) hp⟩

theorem finite_hit (h : Descends (A:=A) Sec R) : ∃ M, Absorbs (A:=A) Sec R M := by
  obtain ⟨r,hz,hr⟩ := h
  obtain ⟨t,ht,ht',hs⟩ := small_parameter hr
  let p := chain (A:=A) Sec R
  let N := univ.sup r
  let a := t^N
  have hp (i j) : 0 ≤ p i j := pjl_nonneg _ _ _
  have ha : 0 < a := pow_pos ht _
  have h₁ : a ≤ 1 := pow_le_one₀ ht.le ht'
  refine ⟨1/a,(one_le_div ha).mpr h₁, fun i => (1-t^(r i))/a, by simp [hz],
    fun i => div_nonneg (sub_nonneg.mpr (pow_le_one₀ ht.le ht')) ha.le, ?_,
    fun i => div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg ht.le _)) ha.le⟩
  intro i hi
  obtain ⟨j,hj,hp'⟩ := hs i hi
  have hlow : a ≤ t^(r i) :=
    pow_le_pow_of_le_one ht.le ht' (le_sup (f:=r) (mem_univ i))
  have hstep : 2*t^(r i) ≤ ∑ k, p i k * t^(r k) := by
    refine le_trans ?_ (single_le_sum (f:=fun k => p i k * t^(r k))
      (fun k _ => mul_nonneg (hp i k) (pow_nonneg ht.le _)) (mem_univ j))
    calc
      _ ≤ 2*t^(r j+1) := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one ht.le ht' hj) (by norm_num)
      _ = 2*t*t^(r j) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp' (pow_nonneg ht.le _)
  have hrow : ∑ k, p i k = 1 := pjl_row_one Sec R.R R.unit_right i
  change 1 + ∑ k, p i k * ((1-t^(r k))/a) ≤ _
  simp only [← mul_div_assoc, ← Finset.sum_div, mul_sub, mul_one, sum_sub_distrib, hrow]
  rw [le_div_iff₀ ha,add_mul,div_mul_cancel₀ _ ha.ne']
  linarith

end Casimir

end Kpz.ThermalRegister
