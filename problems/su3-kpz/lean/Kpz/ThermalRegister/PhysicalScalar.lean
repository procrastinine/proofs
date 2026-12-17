import Kpz.ThermalRegister.PhysicalCasimir

/-!
# The scalar coefficient in all physical directions

Summing the diagonal terms and the ordered pairs gives the
variance of the total physical spin. Any basis direction can be
used to normalize that variance.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}
    {ι : Type} {L : ι → Mat α} {ε a b c : ℝ} {X Y : Mat α}
    {t C K : ℝ} {A : PairM α (Fin d)} {R : Gate α d} {H : Mat α}

open Kpz.Profile (normalizedHS normalizedHS_nonneg)

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable {W : Obs d n} {q : One d} {j : Fin n}

namespace ResponsePair
variable {U D : PairM α (Fin d)}


def spread (W : Obs d n) (q : One d) := ntr (W * (sumSpin q n * sumSpin q n))

lemma correlation_direction (hw : SpinInvariant V W) (i j : Fin n)
    (c : Fin N) (v : Fin N → ℝ) :
    correlation W (V.act v) i j = ((∑ a, (v a)^2:ℝ):ℂ) * correlation W (V.T c) i j := by
  unfold correlation
  simp only [Rep.act,loc_sum,loc_smul,Finset.mul_sum,Finset.sum_mul,smul_mul_smul_comm,
    Matrix.mul_smul,ntr_sum,ntr_smul,isotropic hw i j c,mul_ite,mul_zero,Finset.sum_ite_eq',
    mem_univ,ite_true,Complex.ofReal_sum,Complex.ofReal_mul,sq]

lemma spread_direction (hw : SpinInvariant V W) (c : Fin N) (v : Fin N → ℝ) :
    spread W (V.act v) = ((∑ a, (v a)^2:ℝ):ℂ) * spread W (V.T c) := by
  rw [spread,spread,← correlation_sum,← correlation_sum]
  simp only [correlation_direction hw _ _ c,Finset.mul_sum]

lemma sum_symmetric {F : Fin n → Fin n → ℂ} (h : ∀ i j, F i j = F j i) :
    ∑ i, ∑ j, F i j = ∑ i, F i i + 2 * ∑ i, ∑ j ∈ Iio i, F i j := by
  have he (i j : Fin n) :
      F i j = (if i=j then F i i else 0) + (if j < i then F i j else 0) +
        (if i < j then F j i else 0) := by
    rcases lt_trichotomy i j with hl|hl|hl
    · rw [ite_eq_right hl.ne,ite_eq_right hl.not_gt,ite_eq_left hl,zero_add,zero_add,h]
    · subst j
      simp
    · rw [ite_eq_right hl.ne',ite_eq_left hl,ite_eq_right hl.not_gt,zero_add,add_zero]
  have ht : (∑ i, ∑ j, if i < j then F j i else 0) = ∑ i, ∑ j ∈ Iio i, F i j := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter,show univ.filter (· < i) = Iio i by ext; simp]
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [he i j]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,mem_univ,ite_true]
  rw [ht,two_mul,add_assoc]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter,show univ.filter (· < i) = Iio i by ext; simp]

def coefficientSum (W : Obs d n) (q : One d) (U : PairM α (Fin d)) :=
  (∑ i : Fin n, diagonal W q i (entryBracket U U)) +
    ∑ i : Fin n, ∑ j ∈ Iio i, mixed W q i j (entryBracket U U)

omit [Fintype α] [DecidableEq α] in
lemma mixed_act (W : Obs d n) (V : Rep G (Fin d)) (v : Fin N → ℝ)
    (i j : Fin n) (F : Index d → Mat α) :
    mixed W (V.act v) i j F = ∑ a, (v a:ℂ) • mixed W (V.T a) i j F := by
  simp only [mixed,Rep.act,map_sum,map_smul,loc_sum,loc_smul,Finset.sum_mul,Finset.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul,ntr_sum,ntr_smul,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]

variable {s : ℕ} {h : ℝ} (P : Quadratic V α s h)

lemma scaled_direction (hs : 1 ≤ s) (u : ℝ) (hw : SpinInvariant V W) (i j : Fin n)
    (c : Fin N) (v : Fin N → ℝ) :
    let U := (((s:ℝ)/u:ℝ):ℂ) • leading P
    mixed W (V.act v) i j (entryBracket U U) =
      (-(G.Cadj:ℂ) / (u:ℂ)^2 * correlation W (V.T c) i j) • generator P v := by
  dsimp only
  rw [mixed_act,generator,Finset.smul_sum]
  refine sum_congr rfl fun a _ => ?_
  have he : correlation W (V.T a) i j = correlation W (V.T c) i j :=
    (isotropic hw i j c a a).trans (ite_eq_left rfl)
  rw [scaled_mixed P hs u hw,he,smul_comm]

lemma scaled_local (hs : 1 ≤ s) (u : ℝ) (hw : SpinInvariant V W) (i : Fin n)
    (c : Fin N) (v : Fin N → ℝ) :
    let U := (((s:ℝ)/u:ℝ):ℂ) • leading P
    diagonal W (V.act v) i (entryBracket U U) =
      (-(G.Cadj:ℂ) / (2*(u:ℂ)^2) * correlation W (V.T c) i i) • generator P v := by
  have he := scaled_direction P hs u hw i i c v
  dsimp only at he ⊢
  rw [mixed_self hw] at he
  apply_fun (fun X : Mat α => (1/2:ℂ) • X) at he
  rw [smul_smul,show (1/2:ℂ)*2 = 1 by norm_num,one_smul,smul_smul] at he
  rw [he]
  congr 1
  ring

lemma summed (hs : 1 ≤ s) (u : ℝ) (hw : SpinInvariant V W) (c : Fin N) (v : Fin N → ℝ) :
    coefficientSum W (V.act v) ((((s:ℝ)/u:ℝ):ℂ) • leading P) =
      (-(G.Cadj:ℂ) / (2*(u:ℂ)^2) * spread W (V.T c)) • generator P v := by
  unfold coefficientSum
  simp only [scaled_local P hs u hw _ c v,scaled_direction P hs u hw _ _ c v,
    ← Finset.sum_smul,← Finset.mul_sum,← add_smul]
  rw [spread,← correlation_sum,sum_symmetric (correlation_symm W (V.T c))]
  congr 1
  ring

end ResponsePair
end Kpz.ThermalRegister.Response

