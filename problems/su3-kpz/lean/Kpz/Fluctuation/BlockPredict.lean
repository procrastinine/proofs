import Kpz.Fluctuation.Drift

/-!
# Predicting a register through a block

Each site contributes an increment computed from the same estimate
at the entrance to the block. Only the deterministic relaxation acts
on the updated prediction.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

variable {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]

def past (G : Gate α d) (n : ℕ) :=
  spectatorGate (sweepHom G n) (sweepHom_adj G n) G

def old (F : Colours α d) (n : ℕ) := placed (auxHom α (Cfg d n)) F

def appendSite {n : ℕ} (P : Colours ((α × Cfg d n) × Fin d) d) :=
  placed (attach α d n).toAlgHom P

def predictBlock (F : Colours α d) (c : Fin d → Fin d → ℂ) (z : ℂ) (ε t : ℝ) :
    ∀ n : ℕ, Colours (α × Cfg d n) d
  | 0 => old F 0
  | n+1 => appendSite (advance (predictBlock F c z ε t n) c z (predict (old F n) ε t))

omit [NeZero d] in
lemma mass_placed (f : Mat α →ₐ[ℂ] Mat β) (hf : ∀ A, (f A)ᴴ = f Aᴴ)
    (F : Colours α d) : mass (placed f F) = mass F := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [placed,ms,hf,← map_mul]
  exact congrArg Complex.re (ntr_embedding f.toLinearMap (map_one f) (map_mul f) _)

omit [NeZero d] in
lemma separation_placed (f : Mat α →ₐ[ℂ] Mat β) (hf : ∀ A, (f A)ᴴ = f Aᴴ)
    (F H : Colours α d) : separation (placed f F) (placed f H) = separation F H := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [placed,placed,← map_sub,ms,hf,← map_mul]
  exact congrArg Complex.re (ntr_embedding f.toLinearMap (map_one f) (map_mul f) _)

omit [NeZero d] in
lemma mass_past_means (G : Gate α d) :
    mass (constants β (means G)) ≤ d := by
  have h : mass (constants (α × β) (means G)) ≤ d := by
    have he : constants (α × β) (means G) = placed (auxHom α β) (constants α (means G)) := by
      funext i j
      rw [placed,constants,constants,map_smul,map_one]
    rw [he,mass_placed _ (fun A => conjTranspose_auxHom A)]
    exact mass_means G
  have he : constants (α × β) (means G) = placed (siteHom α β) (constants β (means G)) := by
    funext i j
    rw [placed,constants,constants,map_smul,map_one]
  rwa [he,mass_placed _ (fun A => conjTranspose_siteHom A)] at h

omit [Nonempty α] in
lemma old_succ (F : Colours α d) (n : ℕ) :
    old F (n+1) = appendSite (placed (auxHom _ (Fin d)) (old F n)) := by
  funext i j
  change auxHom _ _ (F i j) = attach α d n (auxHom _ _ (auxHom _ _ (F i j)))
  rw [attach_old,xE_aux]

lemma separation_append {n : ℕ} (P Q : Colours ((α × Cfg d n) × Fin d) d) :
    separation (appendSite P) (appendSite Q) = separation P Q :=
  separation_placed _ (fun _ => rfl) _ _

variable {G : Gate α d} {X : Colours α d} {z : ℂ}

omit [Nonempty α] [NeZero d] in
lemma past_zero (G : Gate α d) : entries (past G 0) = old (entries G) 0 := by
  funext i j
  change sweepHom G 0 (entries G i j) = _
  rw [sweepHom_apply,show G.Ug (r:=0) = 1 from rfl,conjTranspose_one,one_mul,mul_one]
  rfl

lemma past_succ (h : Carries G X z) (n : ℕ) :
    entries (past G (n+1)) = appendSite (advance (entries (past G n)) (means G) z
      (output (past G n))) :=
  funext fun i => funext fun j => entry_step h (affine_means h) n i j

lemma fixed_error (h : Carries G X z) {F : Colours α d}
    (hF : separation (entries G) F ≤ d) (n : ℕ) :
    separation (entries (past G n)) (old F n) ≤
      separation (entries G) F + n * ‖z‖^2 * (10*d) := by
  induction n with
  | zero =>
    rw [past_zero,old,old,separation_placed _ (fun A => conjTranspose_auxHom A)]
    simp
  | succ n ih =>
    have hm : mass (advance (entries (past G n)) (means G) z (output (past G n))) =
        mass (entries (past G n)) := by
      have he : mass (entries (past G (n+1))) = d := entries_energy _
      rw [past_succ h,appendSite,mass_placed _ (fun _ => rfl)] at he
      exact he.trans (entries_energy _).symm
    rw [past_succ h,old_succ,separation_append]
    refine (advance_fixed _ _ _ _ _ hm).trans ?_
    have h₁ : mass (old F n) ≤ 4*d := by
      rw [old,mass_placed _ (fun A => conjTranspose_auxHom A)]
      exact (mass_from_error (entries G) F).trans (by rw [show mass (entries G) = d from entries_energy _]; linarith)
    have h₂ : mass (entries (past G n)) = d := entries_energy _
    have h₃ : mass (constants (α × Cfg d n) (means G)) ≤ d := mass_past_means G
    push_cast
    linarith only [ih, mul_le_mul_of_nonneg_left
      (show mass (entries (past G n)) + mass (constants (α × Cfg d n) (means G)) +
        2 * mass (old F n) ≤ 10*d by linarith) (sq_nonneg ‖z‖)]

def blockError (G : Gate α d) (F : Colours α d) (z : ℂ) (ε t : ℝ) (n : ℕ) :=
  separation (entries (past G n)) (predictBlock F (means G) z ε t n)

lemma blockError_zero (G : Gate α d) (F : Colours α d) (z : ℂ) (ε t : ℝ) :
    blockError G F z ε t 0 = separation (entries G) F := by
  rw [blockError,past_zero,predictBlock,old,old,
    separation_placed _ (fun A => conjTranspose_auxHom A)]

lemma blockError_succ (h : Carries G X z) (F : Colours α d) (ε t : ℝ) (n : ℕ) :
    blockError G F z ε t (n+1) ≤ (1-‖z‖^2)^2 * blockError G F z ε t n +
      ‖z‖^2 * separation (output (past G n)) (predict (old F n) ε t) := by
  rw [blockError,past_succ h,predictBlock,separation_append]
  exact advance_error _ _ _ _ _ _


end Kpz.Fluctuation
