import Kpz.Fluctuation.Recovery
import Kpz.Fluctuation.SharedSite

/-!
# Predicting the outgoing colour

The entries of an outgoing matrix unit are the products of entries
of the gate. A regularized prediction of those products gives a
single estimate for all output colours at once.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]

open Kpz.Profile.Scatter

def entries (G : Gate α d) : Colours α d := ent G.R

def observed (F : Colours α d) := Function.uncurry F

def predict (F : Colours α d) (ε t : ℝ) (i j : Fin d) : Pair α d :=
  (t:ℂ) • flatten (Matrix.of fun k l => Estimate.model (observed F) ε (i,k) (j,l))

omit [Nonempty α] [NeZero d] in
lemma predict_entry (F : Colours α d) (ε t : ℝ) (i j k l : Fin d) :
    ent (predict F ε t i j) k l = (t:ℂ) • Estimate.model (observed F) ε (i,k) (j,l) := rfl

omit [Nonempty α] [NeZero d] in
lemma output_entry (U : Gate α d) (i j k l : Fin d) :
    ent (output U i j) k l = (entries U i k)ᴴ * entries U j l := by
  rw [output]
  simp only [ent_mul,ent_site,ent_conjTranspose,eu_apply,ite_smul,one_smul,zero_smul,
    mul_ite,Matrix.mul_one,Matrix.mul_zero,ite_and,entries]
  simp

omit [Nonempty α] [NeZero d] in
lemma entries_pair (U : Gate α d) :
    Estimate.pair (observed (entries U)) (observed (entries U)) = (d:ℂ) • 1 := by
  have h (i : Fin d) : ∑ j, entries U i j * (entries U i j)ᴴ = 1 := by
    have hh := congrArg (fun Y => ent Y i i) U.unit_right
    simpa only [entries,ent_mul,ent_one,ite_true,ent_conjTranspose] using hh
  rw [Estimate.pair,Fintype.sum_prod_type]
  simp only [observed,Function.uncurry_apply_pair,h,sum_const,card_univ,
    Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ]

omit [NeZero d] in
lemma entries_energy (U : Gate α d) :
    ∑ i, ∑ j, ms (entries U i j) = (d:ℝ) := by
  have h : (ntr (Estimate.pair (observed (entries U)) (observed (entries U)))).re = d := by
    rw [entries_pair,ntr_smul,ntr_one,mul_one,Complex.natCast_re]
  rw [Estimate.pair,Fintype.sum_prod_type] at h
  simp only [observed,Function.uncurry_apply_pair,ntr_sum,Complex.re_sum] at h
  refine Eq.trans ?_ h
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [ms,ntr_mul_comm]

variable {ε t : ℝ}

theorem prediction_error (U : Gate α d) (F : Colours α d) (he : 0 < ε) (ht : 0 ≤ t) :
    d * separation (output U) (predict F ε t) ≤
      (d:ℝ)^2 + t^2 - 2*t*(d - separation (entries U) F - ε) := by
  let A := observed (entries U)
  let B := observed F
  have hh : d * separation (output U) (predict F ε t) =
      ∑ x, ∑ y, ms ((A x)ᴴ*A y - (t:ℂ) • Estimate.model B ε x y) := by
    simp only [separation,Finset.mul_sum,ms_entries,ent_sub,output_entry,predict_entry,
      Fintype.sum_prod_type,A,B,observed,Function.uncurry_apply_pair]
    exact sum_congr rfl fun _ _ => sum_comm
  have h₁ : (∑ x, ∑ y, ms ((A x)ᴴ*A y)) = (d:ℝ)^2 := by
    have h := congrArg (fun x : ℝ => (d:ℝ)*x) (output_energy U)
    simp only [Finset.mul_sum,ms_entries,output_entry] at h
    rw [sq]
    refine Eq.trans ?_ h
    simp only [Fintype.sum_prod_type,A,observed,Function.uncurry_apply_pair]
    exact sum_congr rfl fun _ _ => sum_comm
  have h₂ := Estimate.model_overlap A B he
  have h₃ : (ntr (Estimate.pair A A)).re = d := by
    rw [entries_pair,ntr_smul,ntr_one,mul_one,Complex.natCast_re]
  have h₄ : (∑ i, ms (A i-B i)) = separation (entries U) F := by rw [Fintype.sum_prod_type]; rfl
  rw [h₃,h₄] at h₂
  rw [hh]
  simp only [ms_sub,ms_scale,Complex.norm_real,Real.norm_eq_abs,sq_abs,Matrix.mul_smul,
    ntr_smul,Complex.re_ofReal_mul,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,h₁]
  have h₅ := mul_le_mul_of_nonneg_left (Estimate.model_energy B he) (sq_nonneg t)
  linarith only [h₅,mul_le_mul_of_nonneg_left h₂ ht]

end Kpz.Fluctuation
