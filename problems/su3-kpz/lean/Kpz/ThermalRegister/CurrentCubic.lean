import Kpz.ThermalRegister.CurrentContraction

/-!
# The cubic coefficient and the ordered spin charge

After taking the auxiliary trace, the two physical sites in the leading
term contribute an oriented spin pair. Summing these pairs in their
original order gives the open-chain Yangian charge.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalCurrent.Quadratic

variable {s : ℕ} {h u t C : ℝ} (P : Quadratic V α s h)

def raw (a : Fin N) (p q : Index d) :=
  ntr (cubic P.W p q * P.T a)

lemma raw_expand (a : Fin N) (p q : Index d) : raw P a p q =
    ∑ b, component (1 : One d) q.1 * component (V.T b) q.2 *
      (-ntr (quadratic P.W p * adM (P.T b) (P.T a))) := by
  rw [raw,cubic,entry_one,Matrix.mul_smul,Matrix.mul_one,map_smul,comm_entry]
  simp only [Finset.smul_sum,Finset.sum_mul,Matrix.smul_mul,ntr_sum,ntr_smul]
  refine sum_congr rfl fun b _ => ?_
  rw [ntr_ad]
  simp only [component,mul_assoc]

lemma raw_term (a : Fin N) (p : Index d) (j : Fin n) :
    oneTerm (raw P a) p j =
      ∑ b, (-ntr (quadratic P.W p * adM (P.T b) (P.T a))) • loc j (V.T b) := by
  simp only [oneTerm,Matrix.mul_smul,Matrix.mul_one,raw_expand,Finset.sum_smul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun b _ => (collapse _ _ _ _).trans (by rw [Matrix.one_mul])

variable {P} {z : ℂ}
  (hz : ∀ a b, ntr (P.T a * P.T b) = if a = b then z else 0)
include hz

lemma bracket_trace (i : Fin n) (a b : Fin N) :
    (∑ p : Index d, (-ntr (quadratic P.W p * adM (P.T b) (P.T a))) • physical i p) =
      ((G.Cadj:ℂ)*z/2) • loc i (adM (V.T b) (V.T a)) := by
  rw [P.bracket,ad_apply,V.comm,loc_smul,loc_sum]
  simp only [Matrix.mul_smul,Finset.mul_sum,ntr_smul,ntr_sum,← Finset.sum_neg_distrib,
    Finset.sum_smul,Finset.smul_sum,neg_smul,loc_smul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun c _ => ?_
  have he := congrArg (fun X => (-(Complex.I*(G.f b a c:ℂ))) • X) (quadratic_trace hz i c)
  simp only [Finset.smul_sum,smul_smul] at he
  refine Eq.trans ?_ (he.trans ?_)
  · exact sum_congr rfl fun p _ => by module
  · module

lemma raw_pair (i j : Fin n) (a : Fin N) :
    twoTerm (raw P a) i j =
      ((G.Cadj:ℂ)*z/2) • ∑ b, loc i (adM (V.T b) (V.T a)) * loc j (V.T b) := by
  simp only [twoTerm,raw_term,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.smul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [Matrix.mul_smul,← Matrix.smul_mul,← Finset.sum_mul,bracket_trace hz]

omit hz in
lemma scaled_coefficient (P : Quadratic V α s h) (hs : 1 ≤ s) (u : ℝ)
    (a : Fin N) (p q : Index d) :
    coefficient (leading P) (P.T a) ((s:ℝ)/u) p q =
      (Complex.I / (u:ℂ))^3 * raw P a p q := by
  have he : (((s:ℝ)/u:ℝ):ℂ) • leading P = (Complex.I / (u:ℂ)) • P.W := by
    have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hs
    rw [leading,scaled,ite_eq_right (by decide : ¬ false = true),
      Complex.ofReal_div,Complex.ofReal_natCast,smul_smul,smul_smul]
    congr 1
    field_simp
  rw [coefficient,he,cubic_scale,Matrix.smul_mul,ntr_smul,raw]

theorem local_coefficient (hs : 1 ≤ s) (u : ℝ) (a : Fin N) (i j : Fin n) :
    twoTerm (coefficient (leading P) (P.T a) ((s:ℝ)/u)) i j =
      ((G.Cadj:ℂ)*z/(2*(u:ℂ)^3)) • (-Complex.I) •
        ∑ b, loc i (adM (V.T b) (V.T a)) * loc j (V.T b) := by
  have he : twoTerm (coefficient (leading P) (P.T a) ((s:ℝ)/u)) i j =
      (Complex.I/(u:ℂ))^3 • twoTerm (raw P a) i j := by
    simp only [twoTerm,oneTerm,scaled_coefficient P hs,Finset.mul_sum,Finset.smul_sum,Matrix.mul_smul,
      smul_smul]
  rw [he,raw_pair hz,smul_smul,smul_smul]
  congr 1
  rw [div_pow,show Complex.I^3 = -Complex.I by rw [pow_succ,Complex.I_sq,neg_one_mul]]
  ring

theorem ordered_coefficient (hs : 1 ≤ s) (u : ℝ) (a : Fin N) (n : ℕ) :
    pairs (twoTerm (coefficient (leading P) (P.T a) ((s:ℝ)/u))) (univ : Finset (Fin n)) =
      ((G.Cadj:ℂ)*z/(2*(u:ℂ)^3)) • ordered V (V.T a) n := by
  rw [pairs,Finset.sum_comm]
  conv_rhs => rw [Kpz.Yangian.ordered,Finset.sum_comm]
  simp only [Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, show univ.filter (· < j) = Iio j by ext; simp]
  simp only [local_coefficient hz hs,Finset.smul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

end Kpz.ThermalRegister.Response

