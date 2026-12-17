import Kpz.ThermalRegister.VertexTranspose
import Kpz.Profile.WaveGate

/-!
# Reversing a row coefficient

A fixed pair of physical configurations selects a word of linear
maps on the register. The adjoint of the word has the reverse order
even when the weight on scalars is zero.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker

namespace Kpz.ThermalRegister

open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)


open Kpz.Profile

variable {n : ℕ} {A} {Sec : LaxData.Sectors A.T}

/-- The register weight on a sum of sectors. -/
def metric (Sec : LaxData.Sectors A.T) (D : Fin (Sec.k+1) → ℝ)
    (X : Matrix α α ℂ) := ∑ i, (D i:ℂ) • Sec.P i X

theorem metric_sector (D : Fin (Sec.k+1) → ℝ) (X : Matrix α α ℂ) (i : Fin (Sec.k+1)) :
    metric (A := A) Sec D (Sec.P i X) = (D i:ℂ) • Sec.P i X := by
  rw [metric, sum_eq_single i]
  · rw [Sec.P_idem]
  · intro j _ hj
    rw [Sec.P_orth hj, smul_zero]
  · simp

variable (R : Gate α d)

def reversible (Sec : LaxData.Sectors A.T) (D : Fin (Sec.k+1) → ℝ) : Prop :=
  ∀ X Y a b, pairing (blkM (vcj R.R X) a b) (metric (A := A) Sec D Y) =
    pairing (metric (A := A) Sec D X) (blkM (vcj R.Rᴴ Y) b a)

theorem Ratios.reversible (B : Ratios A Sec) {κ c W u : ℝ} (hW : 0 < W)
    (hZ : Zof A κ c * Zof A κ c = (W:ℂ) • 1)
    (hR : R.R = Rof A κ c W u) : reversible (A := A) R Sec B.D := by
  intro X Y a b
  have he : (Rof A κ c W u)ᴴ = -Rof A κ c W (-u) := by
    rw [Rof_conjTranspose, Rof, neg_sq, Complex.ofReal_neg, neg_smul, ← smul_neg,
      neg_add, neg_neg, sub_eq_add_neg]
  have he' : vcj R.Rᴴ Y = vcj (Rof A κ c W (-u)) Y := by
    rw [hR, he, vcj_apply, vcj_apply, conjTranspose_neg, Matrix.neg_mul, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg]
  rw [he', hR, metric, metric]
  conv_lhs => arg 1; rw [← Sec.sum_apply X]
  conv_rhs => arg 2; rw [← Sec.sum_apply Y]
  simp only [map_sum, blkM_sum]
  rw [pairing_sum, pairing_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [pairing_sum', pairing_sum']
  refine sum_congr rfl fun j _ => ?_
  rw [pairing_smul', pairing_smul, Complex.star_def, Complex.conj_ofReal]
  exact B.vertex κ c W u X Y a b hW hZ i j

/-- Product of the selected site maps in the order of scattering. -/
def word (l : List (Fin n)) (a b : Cfg d n) (X : Matrix α α ℂ) :=
  l.foldl (fun M j => blkM (vcj R.R M) (a j) (b j)) X

theorem word_cons (j : Fin n) (l : List (Fin n)) (a b : Cfg d n) (X : Matrix α α ℂ) :
    word R (j::l) a b X = word R l a b (blkM (vcj R.R X) (a j) (b j)) := rfl

theorem word_last (j : Fin n) (l : List (Fin n)) (a b : Cfg d n) (X : Matrix α α ℂ) :
    word R (l ++ [j]) a b X = blkM (vcj R.R (word R l a b X)) (a j) (b j) := by
  rw [word, List.foldl_append]
  rfl

theorem word_update {j : Fin n} {l : List (Fin n)} (hj : j ∉ l)
    (a b : Cfg d n) (x : Fin d) (X : Matrix α α ℂ) :
    word R l (Function.update a j x) (Function.update b j x) X = word R l a b X := by
  induction l generalizing X with
  | nil => rfl
  | cons k l ih =>
    simp only [List.mem_cons, not_or] at hj
    rw [word_cons, word_cons, ih hj.2, Function.update_of_ne (Ne.symm hj.1),
      Function.update_of_ne (Ne.symm hj.1)]

theorem word_coefficient [NeZero d] (l : List (Fin n)) (hl : l.Nodup)
    (a b : Cfg d n) (hab : ∀ j, j ∉ l → a j = b j) (X : Matrix α α ℂ) :
    blkM (vcj (R.Ul l) X) a b = word R l a b X := by
  induction l using List.reverseRecOn generalizing a b with
  | nil =>
    have he : a = b := funext fun j => hab j (by simp)
    rw [Gate.Ul_nil, vcj_apply, conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      blkM_kron, he, Matrix.one_apply_eq, one_smul]
    rfl
  | append_singleton l j ih =>
    simp only [List.nodup_append, List.nodup_singleton, true_and] at hl
    have hj : j ∉ l := fun h => hl.2 j h j List.mem_cons_self rfl
    have hcomm := R.comm_Ul_of_ne (j := j) l fun i hi he => hj (he ▸ hi)
    have hY : (SU α j).Comm (vcj (R.Ul l) X) :=
      (SU α j).comm_mul ((SU α j).comm_mul hcomm.2 (SU_comm_auxHom j _)) hcomm.1
    have he : vcj (R.Ul (l ++ [j])) X = (R.Rg j)ᴴ * vcj (R.Ul l) X * R.Rg j := by
      rw [Gate.Ul_append, Gate.Ul_cons, Gate.Ul_nil, Matrix.mul_one, vcj_apply, vcj_apply,
        conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have hout : ∀ k, k ∉ l → Function.update a j (0:Fin d) k = Function.update b j 0 k := by
      intro k hk
      by_cases hkj : k = j
      · simp [hkj]
      rw [Function.update_of_ne hkj, Function.update_of_ne hkj]
      exact hab k (by simp [hk,hkj])
    rw [he, blkM_conj_Rg R hY 0, ih hl.1 _ _ hout, word_update R hj, word_last]

theorem inverse_word (l : List (Fin n)) :
    (inverseGate R).Ul l.reverse = (R.Ul l)ᴴ := by
  induction l with
  | nil => rw [List.reverse_nil, Gate.Ul_nil, Gate.Ul_nil, conjTranspose_one]
  | cons j l ih =>
    rw [List.reverse_cons, Gate.Ul_append, ih, Gate.Ul_cons, Gate.Ul_nil, Matrix.mul_one,
      inverseGate_Rg, Gate.Ul_cons, conjTranspose_mul]

variable {R} {D : Fin (Sec.k+1) → ℝ}

theorem metric_pairing (X Y : Matrix α α ℂ) :
    pairing X (metric (A := A) Sec D Y) = pairing (metric (A := A) Sec D X) Y := by
  simp only [metric, pairing_sum, pairing_sum', pairing_smul, pairing_smul', Complex.star_def,
    Complex.conj_ofReal, pairing_proj A]

theorem reversible.word_pair (h : reversible (A := A) R Sec D) (l : List (Fin n))
    (a b : Cfg d n) (X Y : Matrix α α ℂ) :
    pairing (word R l a b X) (metric (A := A) Sec D Y) =
      pairing (metric (A := A) Sec D X) (word (inverseGate R) l.reverse b a Y) := by
  induction l generalizing X with
  | nil =>
    exact metric_pairing X Y
  | cons j l ih =>
    rw [word_cons, ih, List.reverse_cons, word_last, ← metric_pairing]
    exact h X (word (inverseGate R) l.reverse b a Y) (a j) (b j)

theorem reversible.row [NeZero d] (h : reversible (A := A) R Sec D)
    (a b : Cfg d n) (X Y : Matrix α α ℂ) (i j : Fin (Sec.k+1)) :
    (D j:ℂ) * pairing (blkM (vcj R.Ug (Sec.P i X)) a b) (Sec.P j Y) =
    (D i:ℂ) * pairing (Sec.P i X) (blkM (vcj R.Ugᴴ (Sec.P j Y)) b a) := by
  have he := h.word_pair (lI n) a b (Sec.P i X) (Sec.P j Y)
  rw [← word_coefficient R _ (lI_nodup n) _ _ (fun k hk => (hk (mem_lI k)).elim),
    ← word_coefficient _ _ (List.nodup_reverse.mpr (lI_nodup n)) _ _
      (fun k hk => (hk (List.mem_reverse.mpr (mem_lI k))).elim),
    inverse_word, metric_sector, metric_sector, pairing_smul', pairing_smul, Complex.star_def,
    Complex.conj_ofReal] at he
  exact he

end Kpz.ThermalRegister
