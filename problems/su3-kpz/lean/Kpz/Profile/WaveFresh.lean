import Kpz.Profile.WaveContraction
import Kpz.Profile.WaveGate

/-!
# Absorption without a multiplicity assumption

A fresh site contributes the same input block at each diagonal entry.
The one-site estimate therefore sums over all other sites. Iterating
this contraction gives exponential decay of the auxiliary traceless part
with constants independent of the dimension of the auxiliary space.
-/
noncomputable section
open Real Matrix
open scoped Kronecker
namespace Kpz.Profile.Casimir

open Kpz.CurrentBound Kpz.LaxFamily Kpz.Rows Kpz.Rows.Gate Kpz.Rows.Finite Kpz.Lax
variable {α : Type} [Fintype α] [DecidableEq α]
variable {N d r : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting N d}
variable {A : Rep S.𝔤 α} {c₀ W t : ℝ} {G : Gate α d}

omit [NeZero d] in
private lemma split_site (j : Fin r) (x₀ : Fin d)
    (F : Cfg d r → Cfg d r → Fin d → Fin d → ℝ) :
    let D := Finset.univ.filter (fun σ : Cfg d r => σ j = x₀)
    ∑ x, ∑ y, F (Function.update x j x₀) (Function.update y j x₀) (x j) (y j) =
      ∑ σ ∈ D, ∑ τ ∈ D, ∑ a, ∑ b, F σ τ a b := by
  intro D
  rw [sum_cfg_split j x₀ (fun σ a => ∑ y, F σ (Function.update y j x₀) a (y j))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp_rw [fun a => sum_cfg_split j x₀ (fun τ b => F σ τ a b)]
  exact Finset.sum_comm

/-- Extending a one-site quadratic inequality to an arbitrary spectator
space, provided the site being processed is fresh. -/
theorem fresh_step (h : ∀ Y, jointForm A W (vcj G.R Y) ≤ t*d*auxiliaryForm A W Y)
    {j : Fin r} {X : Matrix (α × Cfg d r) (α × Cfg d r) ℂ}
    (hx : (SU α j).Comm X) :
    jointForm A W ((G.Rg j)ᴴ * X * G.Rg j) ≤ t*jointForm A W X := by
  let x₀ : Fin d := ⟨0,Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let F (σ τ : Cfg d r) (a b : Fin d) :=
    auxiliaryForm A W (blkM (vcj G.R (blkM X σ τ)) a b) -
      t * (if a = b then auxiliaryForm A W (blkM X σ τ) else 0)
  have hb (x y : Cfg d r) :
      auxiliaryForm A W (blkM ((G.Rg j)ᴴ * X * G.Rg j) x y) - t*auxiliaryForm A W (blkM X x y) =
        F (Function.update x j x₀) (Function.update y j x₀) (x j) (y j) := by
    rw [blkM_conj_Rg G hx x₀]
    unfold F
    have he : blkM X x y = if x j = y j then
        blkM X (Function.update x j x₀) (Function.update y j x₀) else 0 := by
      ext a b
      simp only [blkM,Matrix.of_apply]
      rw [SU_comm_apply hx x₀]
      split <;> simp
    rw [he]
    split
    · rfl
    simp [auxiliaryForm,hn]
  rw [joint_blocks,joint_blocks,← sub_nonpos]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,hb]
  rw [split_site j x₀ F]
  refine Finset.sum_nonpos fun σ _ => Finset.sum_nonpos fun τ _ => ?_
  simp only [F,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [sub_nonpos,← joint_blocks,← mul_assoc]
  exact h _

theorem fresh_iteration (ht : 0 ≤ t)
    (h : ∀ Y, jointForm A W (vcj G.R Y) ≤ t*d*auxiliaryForm A W Y)
    (l : List (Fin r)) (hl : l.Nodup)
    (X : Matrix (α × Cfg d r) (α × Cfg d r) ℂ) (hx : ∀ j ∈ l, (SU α j).Comm X) :
    jointForm A W ((G.Ul l)ᴴ * X * G.Ul l) ≤ t^l.length * jointForm A W X := by
  induction l generalizing X with
  | nil => simp [Gate.Ul_nil]
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    have hc : ∀ i ∈ l, (SU α i).Comm ((G.Rg j)ᴴ * X * G.Rg j) := by
      intro i hi
      have hij : i ≠ j := by rintro rfl; exact hl.1 hi
      obtain ⟨h₁,h₂⟩ := G.comm_Rg_of_ne hij
      exact (SU α i).comm_mul ((SU α i).comm_mul h₂ (hx i (List.mem_cons_of_mem _ hi))) h₁
    have he : (G.Ul (j::l))ᴴ * X * G.Ul (j::l) =
        (G.Ul l)ᴴ * ((G.Rg j)ᴴ * X * G.Rg j) * G.Ul l := by
      rw [Gate.Ul_cons,conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [he,List.length_cons,pow_succ,mul_assoc (t^l.length)]
    have h₁ := ih hl.2 ((G.Rg j)ᴴ * X * G.Rg j) hc
    have h₂ := fresh_step (G := G) h (hx j List.mem_cons_self)
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (pow_nonneg ht l.length))

variable [Nonempty α]

lemma absorbs_of_form (hS : IsDefiningSU S) (hw : 0 < W)
    (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1)
    (ht : 0 ≤ 1-t) (h : ∀ Y, jointForm A W (vcj G.R Y) ≤ (1-t)*d*auxiliaryForm A W Y) :
    G.Absorbs (√2) (t/2) 1 := by
  intro n l hl X hx
  let Z := (G.Ul l)ᴴ * X * G.Ul l
  let B := Z - siteHom α (Cfg d n) (ptrA Z)
  have h₁ := (joint_bounds hS hw hz Z).1
  have h₂ := (joint_bounds hS hw hz X).2
  have h₃ := fresh_iteration ht h l hl X hx
  have hp := scale_pos (d_one S) hw
  have hx' : hn (X - siteHom α (Cfg d n) (ptrA X))^2 ≤ hn X^2 := by
    have := hn_sq_pyth X
    nlinarith only [this,sq_nonneg (hn (siteHom α (Cfg d n) (ptrA X)))]
  have he : (1-t)^l.length ≤ exp (-t*l.length) := by
    rw [mul_comm,exp_nat_mul]
    exact pow_le_pow_left₀ ht (by linarith only [add_one_le_exp (-t)]) _
  have h₄ : hn B^2 ≤ 2*exp (-t*l.length)*hn X^2 := by
    apply le_of_mul_le_mul_left _ hp
    refine (h₁.trans (h₃.trans ((mul_le_mul_of_nonneg_left h₂ (pow_nonneg ht _)).trans ?_)))
    calc
      _ ≤ exp (-t*l.length)*(2*(potentialScale d W * hn X^2)) := by gcongr
      _ = _ := by ring
  refine (sq_le_sq₀ (hn_nonneg _) (mul_nonneg (by positivity) (hn_nonneg _))).mp (h₄.trans_eq ?_)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num),← Real.exp_nat_mul]
  push_cast
  ring_nf

/-- The defining site, irreducibility of the auxiliary representation
and the quadratic interaction identity suffice for absorption. -/
theorem real_absorption (hS : IsDefiningSU S) (hw : 0 < W)
    (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1)
    (u : ℝ) (hG : G.R = Rof A 2 c₀ W u) :
    G.Absorbs (√2) (decrease d W u/2) 1 ∧
      (inverseGate G).Absorbs (√2) (decrease d W u/2) 1 := by
  have ht := decrease_le_one (d_one S) hw u
  constructor
  · refine absorbs_of_form hS hw hz ht fun Y => ?_
    rw [hG]
    exact single_step hS hw hz u Y
  · refine absorbs_of_form hS hw hz ht fun Y => ?_
    change jointForm A W (vcj G.Rᴴ Y) ≤ _
    rw [hG]
    exact inverse_step hS hw hz u Y

end Kpz.Profile.Casimir
