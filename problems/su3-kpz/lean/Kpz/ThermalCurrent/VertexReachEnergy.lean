import Kpz.ThermalCurrent.VertexReachYangian

/-!
# Dissipation into the physical sites

The squared Hilbert--Schmidt norm left on nonscalar register
operators is a decreasing sequence of quadratic forms. Equality for
all times forces invisibility, since the discarded part measures
the trace of each physical block.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary
open Filter Topology

namespace Reach

variable {ι : Type} {A : ι → Mat α} {g : ι → ℕ} {R : Gate α d}
    {n m : ℕ} {X Y : Mat α}

open Kpz.ThermalRegister Kpz.ThermalRegister.Casimir Kpz.Profile.Scatter.Gap
variable [Nonempty α] [NeZero d]

def cost (R : Gate α d) : ℕ → Mat α → ℝ
  | 0, X => hn (X - ntr X • 1)^2
  | n+1, X => (∑ i, ∑ j, cost R n (step R i j X)) / (d:ℝ)

omit [NeZero d] in
lemma cost_split (R : Gate α d) (X : Mat α) :
    hn X ^ 2 = cost R 0 X + hn (ntr X • (1 : Mat α))^2 := by
  let B : Mat α := ntr X • 1
  have ht : trace B = trace X := by
    rw [show B = _ from rfl,trace_smul,trace_one,smul_eq_mul,ntr,mul_comm,
      ← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),one_mul]
  have he : ip B X = ip B B := by
    rw [ip,ip,pairing,pairing,show Bᴴ = star (ntr X) • (1 : Mat α) by
      dsimp only [B]; rw [conjTranspose_smul,conjTranspose_one],
      Matrix.smul_mul,Matrix.smul_mul,one_mul,one_mul,trace_smul,trace_smul,ht]
  change hn X^2 = hn (X-B)^2 + hn B^2
  rw [← ip_self (X-B),ip_sub,ip_sub',ip_sub',ip_comm X B,he,ip_self,ip_self]
  ring

omit [NeZero d] in
lemma cost_start (R : Gate α d) (X : Mat α) : cost R 0 X ≤ hn X^2 := by
  rw [cost_split R X]
  exact le_add_of_nonneg_right (sq_nonneg _)

omit [NeZero d] [Nonempty α] in
lemma cost_succ (R : Gate α d) (n : ℕ) (X : Mat α) : cost R (n+1) X =
    (∑ i, ∑ j, cost R n (step R i j X)) / (d:ℝ) := by rw [cost]

omit [NeZero d] in
lemma cost_shift (R : Gate α d) (n : ℕ) (X : Mat α) (z : ℂ) :
    cost R n (X - z • 1) = cost R n X := by
  induction n generalizing X z with
  | zero =>
    simp only [cost,ntr_sub,ntr_smul,ntr_one,mul_one,sub_smul]
    congr 2
    abel
  | succ n ih =>
    rw [cost_succ,cost_succ]
    apply congrArg (fun t : ℝ => t / (d:ℝ))
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have ho : step R i j 1 = (1:Mat (Fin d)) i j • (1:Mat α) := by
      change blkM (vcj R.R 1) i j = _
      rw [vcj_apply,one_kronecker_one,Matrix.mul_one,R.unit_left,
        ← one_kronecker_one (m := α) (n := Fin d),blkM_kron]
    rw [map_sub,map_smul,ho,smul_smul,ih]

lemma cost_decreasing (R : Gate α d) (n : ℕ) (X : Mat α) :
    cost R (n+1) X ≤ cost R n X := by
  induction n generalizing X with
  | zero =>
    let B : Mat α := X - ntr X • 1
    rw [← cost_shift R (0+1) X (ntr X),cost_succ,div_le_iff₀ (by exact_mod_cast NeZero.pos d : (0:ℝ) < d),mul_comm]
    change _ ≤ (d:ℝ)*hn B^2
    rw [← step_norm R B]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => cost_start _ _
  | succ n ih =>
    rw [cost_succ,cost_succ R n]
    exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => sum_le_sum fun _ _ => ih _) (by positivity)

lemma cost_antitone (R : Gate α d) (X : Mat α) :
    Antitone (fun n => cost R n X) := antitone_nat_of_succ_le fun n => cost_decreasing R n X

lemma cost_le (R : Gate α d) (n : ℕ) (X : Mat α) : cost R n X ≤ hn X^2 :=
  (cost_antitone R X (Nat.zero_le n)).trans (cost_start R X)

lemma cost_exact (he : ∀ n, cost R n X = hn X^2) (i j : Fin d) :
    ∀ n, cost R n (step R i j X) = hn (step R i j X)^2 := by
  intro n
  apply (cost_le _ _ _).eq_or_lt.resolve_right
  intro hs
  have hd : (∑ a, ∑ b, cost R n (step R a b X)) <
      ∑ a, ∑ b, hn (step R a b X)^2 :=
    sum_lt_sum (fun a _ => sum_le_sum fun _ _ => cost_le _ _ _)
      ⟨i,mem_univ i,sum_lt_sum (fun _ _ => cost_le _ _ _) ⟨j,mem_univ j,hs⟩⟩
  have hn := he (n+1)
  rw [cost_succ,div_eq_iff (by exact_mod_cast NeZero.ne d : (d:ℝ) ≠ 0),mul_comm] at hn
  rw [step_norm,hn] at hd
  exact lt_irrefl _ hd

lemma cost_hidden (he : ∀ n, cost R n X = hn X^2) : X ∈ invisible R := by
  intro w
  induction w generalizing X with
  | nil =>
    change trace X = 0
    have hh := cost_split R X
    rw [he] at hh
    have hz := hn_eq_zero (sq_eq_zero_iff.mp (by linarith :
      hn (ntr X • (1:Mat α))^2 = 0))
    have hz' := (smul_eq_zero.mp hz).resolve_right one_ne_zero
    exact (mul_eq_zero.mp hz').resolve_left (inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero))
  | cons i w ih => exact ih (cost_exact he i.1 i.2)

end Reach
end Kpz.ThermalCurrent
