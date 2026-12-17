import Kpz.ThermalRegister.GradedBlocks
import Kpz.ThermalRegister.Uniform

/-!
# A thermal rate with a bounded number of grade changes

For an interval of fixed size the renewal expansion only sees
partitions into at most that many blocks. This allows the polynomial
in the length to be included in the prefactor before averaging.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d d₀ : ℕ} {S : Setting N d₀} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

open DualSectors

variable [Nonempty α] {g : Fin (Sec.k+1) → ℕ} {D : Fin (Sec.k+1) → ℝ}

local notation "σ" => perm (A:=A) Sec
open Real Kpz.Experiment Kpz.Singlet Kpz.ThermalTransport

variable [NeZero d] {η : Bond d} {β B M : ℝ} {R : Gate α d} {r : ℕ}
  {m : Fin (Sec.k+1) → ℝ}

variable {c H z : ℝ}

theorem ThermalRate.fixed_length (h : ThermalRate η β c H) (hM : 1 ≤ M)
    (X : ∀ n, Joint α d n) (k : ℕ)
    (hx : ∀ js : List ℕ, js.length ≤ k+1 →
      square (X (chain η β js).len) (chain η β js).mat ≤
          exp 1 * z^4 * exp (-(hits 1 1 js:ℝ)/M)) :
    thermal η β (X (k+1)) ≤ H * z^2 * exp (-c*((k:ℝ)+1)/M) := by
  let Y (n : ℕ) : Joint α d n := if n = k+1 then X n else 0
  have he : Y (k+1) = X (k+1) := by simp [Y]
  rw [← he]
  apply h hM z Y _ k
  intro js
  unfold Y
  split_ifs with hn
  · rw [chain_length] at hn
    exact hx js ((span_length js).trans_eq hn)
  have hz : square (0:Joint α d (chain η β js).len) (chain η β js).mat = 0 := by
    simp [square,average_apply,← ptrAL_apply,ntr]
  rw [hz]
  positivity

/-- The ratio bound enlarged by the cost of strict decreases. -/
def enlarged (r : ℕ) (B n M k : ℝ) := B * (((k+1)+1) * (B*n)^2 * M)^r

lemma enlarged_bound (r : ℕ) {n k : ℝ} (hB : 1 ≤ B) (hn : 1 ≤ n)
    (hM : 1 ≤ M) (hk : 0 ≤ k) :
    (B*n)^2 * (((k+1)+1) * (B*n)^2 * M)^r ≤ (enlarged r B n M k * n)^4 := by
  have hn' := one_le_mul_of_one_le_of_one_le hB hn
  have hh := one_le_pow₀ (n:=r) (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (show 1 ≤ k+1+1 by linarith) (one_le_pow₀ (n:=2) hn')) hM)
  rw [enlarged,mul_right_comm B,mul_pow _ _ 4]
  exact mul_le_mul (pow_le_pow_right₀ hn' (by decide : 2 ≤ 4))
    (le_self_pow₀ hh (by decide : (4:ℕ) ≠ 0)) (zero_le_one.trans hh) (by positivity)

namespace GradeBounds

variable [NeZero d₀]

variable (C : GradeBounds (A:=A) Sec g D B r)
  (hs : SymmetricBlocks A η β R)
  (h : ThermalRate η β c H)
  (L : Blocks C.grading (stepKernel (A:=A) η β R Sec) M)
  (L' : Blocks C.grading (reverseKernel (A:=A) η β R Sec) M)

include C hs h L L'

theorem rate (a b : α) (k : ℕ) :
    let X := Matrix.single a b (1:ℂ)
    let n := (Fintype.card α:ℝ)
    let bound := H * (enlarged r B n M k * n)^2 * exp (-c*((k:ℝ)+1)/M)
    thermal η β (residual (registerSweep R X (k+1))) ≤ bound ∧
    thermal η β (residual (rightRegister R X (k+1))) ≤ bound := by
  let X := Matrix.single a b (1:ℂ)
  let n := (Fintype.card α:ℝ)
  have hp : 1 ≤ n := by unfold n; exact_mod_cast Fintype.card_pos (α:=α)
  have hh (js : List ℕ) :
      exp 1 * (B*n)^2 * ((((k+1:ℕ):ℝ)+1)*(B*n)^2*M)^r * exp (-(hits 1 1 js:ℝ)/M) ≤
      exp 1 * (enlarged r B n M k * n)^4 * exp (-(hits 1 1 js:ℝ)/M) := by
    rw [Nat.cast_add,Nat.cast_one,mul_assoc (exp 1)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (enlarged_bound r C.size hp L.size (Nat.cast_nonneg k)) (exp_pos _).le) (exp_pos _).le
  constructor
  · apply h.fixed_length L.size (fun n => residual (registerSweep R X n)) k
    intro js hjs
    have ht := (hs.product js).residual_le Sec
      (fun i => (C.chain_estimate β hs L L' js hjs i).1) X
    rw [show hn X ^ 2 = 1 from hn_unit a b, mul_one, vcj_apply, ← auxHom_apply] at ht
    exact ht.trans (hh js)
  · apply h.fixed_length L.size (fun n => residual (rightRegister R X n)) k
    intro js hjs
    have ht := (hs.product js).inverse.residual_le Sec
      (fun i => (C.chain_estimate β hs L L' js hjs i).2) X
    rw [show hn X ^ 2 = 1 from hn_unit a b, mul_one, vcj_apply, ← auxHom_apply,
      conjTranspose_conjTranspose] at ht
    exact ht.trans (hh js)

theorem cost_bound (hH : 0 ≤ H) (k : ℕ) :
    let t := cost η β H * (enlarged r B (Fintype.card α) M k)^2 * (Fintype.card α:ℝ)^4 *
      (k+1) * exp (-c*((k:ℝ)+1)/M)
    weightedStep η β R k ≤ t ∧ reverseWeight η β R k ≤ t := by
  have hz := stepCost_nonneg η β
  constructor
  · exact step_sum hH hz (le_add_of_nonneg_left zero_le_one) _ k
      (fun a b => (C.rate hs h L L' a b k).1)
  · rw [reverseWeight, reverseStep, ← one_mul (∑ _a, ∑ _b, _)]
    exact step_sum hH zero_le_one (le_add_of_nonneg_right hz) _ k
      (fun a b => (C.rate hs h L L' a b k).2)

end GradeBounds

end Kpz.ThermalRegister
