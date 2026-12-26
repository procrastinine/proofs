import Kpz.Graded.BraidSum
import Kpz.Graded.EnergyGradient
import Kpz.Graded.Swap
import Kpz.ThermalOrder.BoundaryDerivative
import Kpz.ThermalCorrected.EdgeResponse

/-!
# Ordered pairs in the graded swap chain

For a charge preserving parity, conjugation by a bond transposition
moves its insertion to the next site. The commutator of a transposition
with that insertion gives the adjacent pair in the ordered sum.
-/

noncomputable section

open Matrix Finset Filter MeasureTheory Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet
open Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalOrder Kpz.Rows Kpz.CurrentBound
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.Graded

variable {d n : ℕ} [NeZero d] {odd : Fin d → Prop} [DecidablePred odd] {ψ p q : One d}

namespace Pairs

def adj (odd : Fin d → Prop) [DecidablePred odd] (q : One d) (n i : ℕ) :=
  -spinDeriv (placed odd (n+1) i) (spinAt q n i)

variable (odd) {i j : ℕ}

lemma square (hi : i < n) :
    placed odd (n+1) i * placed odd (n+1) i = 1 := by
  obtain ⟨hs,hu⟩ := placed_unitary odd (by omega : i+2 ≤ n+1) 0
  rw [hs] at hu
  exact hu

lemma braid (hi : i+1 < n) :
    placed odd (n+1) i * placed odd (n+1) (i+1) * placed odd (n+1) i =
      placed odd (n+1) (i+1) * placed odd (n+1) i * placed odd (n+1) (i+1) := by
  have ht := congrArg (padL d 0 (n+1) i 3) (braid_sites odd)
  have h : i+3 ≤ n+1 := by omega
  have he (j : ℕ) (hj : j+2 ≤ 3) :
      padL d 0 (n+1) i 3 (padL d 0 3 j 2 (bond odd).h) = placed odd (n+1) (i+j) :=
    pad_placed odd h hj
  simp only [padL_mul h,he 0 (by decide),he 1 (by decide),add_zero] at ht
  exact ht

lemma far_spin (hi : i < n) (hj : j ≤ n) (h : j < i ∨ i+1 < j) (q : One d) :
    Commute (placed odd (n+1) i) (spinAt q n j) := by
  rw [show spinAt q n j = loc (⟨j,by omega⟩ : Fin (n+1)) q from spinAt_loc q ⟨j,by omega⟩]
  exact padL_comm_of (by omega : i+2 ≤ n+1) 0 _
    (comm_loc_of_ne (by intro e; have := congrArg Fin.val e; simp only at this; omega) _)
    (comm_loc_of_ne (by intro e; have := congrArg Fin.val e; simp only at this; omega) _)

lemma far_swap (hi : i < n) (hj : j < n) (h : i+1 < j ∨ j+1 < i) :
    Commute (placed odd (n+1) i) (placed odd (n+1) j) :=
  padL_comm_of (by omega : i+2 ≤ n+1) 0 _
    (comm_padL (by omega : j+2 ≤ n+1) 0 _ _ (by simp only; omega) (by simp only; omega))
    (comm_padL (by omega : j+2 ≤ n+1) 0 _ _ (by simp only; omega) (by simp only; omega))

variable {odd}

lemma transport (hq : Block odd q) (hi : i < n) :
    placed odd (n+1) i * spinAt q n i * placed odd (n+1) i = spinAt q n (i+1 : ℕ) := by
  rw [show spinAt q n i = loc (⟨i,by omega⟩ : Fin (n+1)) q from spinAt_loc q ⟨i,by omega⟩,
    show spinAt q n (i+1 : ℕ) = loc (⟨i+1,by omega⟩ : Fin (n+1)) q from spinAt_loc q ⟨i+1,by omega⟩]
  exact placed_moves hq (by omega : i+2 ≤ n+1) 0

private lemma swap_deriv {ι : Type} [Fintype ι] [DecidableEq ι] (A B X : Matrix ι ι ℂ)
    (ha : A*A = 1) :
    A * (-spinDeriv B X) * A = -spinDeriv (A*B*A) (A*X*A) := by
  have he (Y Z : Matrix ι ι ℂ) : A*Y*A*(A*Z*A) = A*(Y*Z)*A := by
    rw [← mul_assoc,← mul_assoc,← mul_assoc,mul_assoc (A*Y) A A,ha,mul_one]
  simp only [spinDeriv,Matrix.mul_neg,Matrix.neg_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_sub,Matrix.sub_mul,he]

lemma relations (hq : Block odd q) (n : ℕ) :
    BraidSum.Relations (placed odd (n+1)) (adj odd q n) n := by
  refine ⟨fun _ => square odd,fun _ => braid odd,fun i hi => ?_,fun i j hi hj h => ?_⟩
  · let A := placed odd (n+1) i
    let B := placed odd (n+1) (i+1)
    have h₁ : A * spinAt q n (i+1 : ℕ) * A = spinAt q n i := by
      rw [← transport hq (by omega : i < n)]
      change A * (A * _ * A) * A = _
      rw [← mul_assoc,← mul_assoc,show A*A=1 from square odd (by omega),one_mul,
        mul_assoc,square odd (by omega : i < n),mul_one]
    have h₂ : B * spinAt q n i * B = spinAt q n i := by
      rw [(far_spin odd hi (show i ≤ n by omega) (by omega) q).eq,
        mul_assoc,square odd hi,mul_one]
    unfold adj
    rw [swap_deriv _ _ _ (square odd (by omega)),swap_deriv _ _ _ (square odd hi),
      braid odd hi,h₁,h₂]
  · have ha := far_swap odd hi hj h
    have hb := far_spin odd hi hj.le (by omega) q
    exact ⟨ha,(((ha.mul_right hb).sub_right (hb.mul_right ha)).smul_right _).neg_right⟩


def ordered (odd : Fin d → Prop) [DecidablePred odd] (q : One d) (n : ℕ) :=
  BraidSum.ordered (placed odd (n+1)) (adj odd q n) n

lemma placed_bond (odd : Fin d → Prop) [DecidablePred odd] (hi : i < n) :
    (bond odd).bondF 0 (n+1) i = placed odd (n+1) i := by
  simpa only [zero_add,placed] using Kpz.Rows.Gate.bondF_eq_padL (bond odd) 0 (by omega : i+2 ≤ n+1)

lemma ordered_total (hψ : Block odd ψ) (hq : Commute q ψ) (n : ℕ) :
    Commute (ordered odd q n) (∑ i : Fin (n+1), loc i ψ) := by
  apply Commute.symm
  apply BraidSum.conserved
  intro i hi
  have h₁ := ((bond odd).bondF_comm_total (bond_conserves hψ) 0 (n+1) i).symm
  rw [placed_bond odd hi] at h₁
  have h₂ : Commute (∑ j : Fin (n+1), loc j ψ) (spinAt q n i) := by
    rw [show spinAt q n i = loc (⟨i,by omega⟩ : Fin (n+1)) q from spinAt_loc q ⟨i,by omega⟩]
    exact (site_total hq _).symm
  exact ⟨h₁,(((h₁.mul_right h₂).sub_right (h₂.mul_right h₁)).smul_right _).neg_right⟩

lemma ordered_bond (hq : Block odd q) (j : Fin n) :
    spinDeriv ((bond odd).bondF 0 (n+1) j.val) (ordered odd q n) =
      ((2 : ℝ) : ℂ) • (loc j.castSucc q - loc j.succ q) := by
  rw [placed_bond odd j.isLt,spinDeriv,ordered,
    BraidSum.commutator (relations hq n) j.isLt,adj,spinDeriv,
    show spinAt q n j.val = loc j.castSucc q from spinAt_loc q j.castSucc]
  let A := placed odd (n+1) j.val
  let X := loc j.castSucc q
  have ha : A*A=1 := square odd j.isLt
  have he : A*X*A = loc j.succ q := placed_moves hq (by omega : j.val+2 ≤ n+1) 0
  have hw : A * (A*X-X*A) - (A*X-X*A) * A = (X-A*X*A)+(X-A*X*A) := by
    rw [mul_sub,sub_mul,← mul_assoc A A,ha,one_mul,mul_assoc X A,ha,mul_one,
      ← mul_assoc]
    abel
  change Complex.I • (A * (-(Complex.I • (A*X-X*A))) -
    (-(Complex.I • (A*X-X*A)))*A) = _
  rw [Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_smul,Matrix.smul_mul,← neg_smul,← neg_smul,
    ← smul_sub,hw,he,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul,
    Complex.ofReal_ofNat,two_smul]

end Pairs

end Kpz.Graded
