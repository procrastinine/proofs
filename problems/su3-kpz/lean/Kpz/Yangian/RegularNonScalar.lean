import Kpz.Yangian.Triangle
import Kpz.Yangian.Ordering
import Kpz.Yangian.LieMetric
import Kpz.Yangian.Tracial

/-!
# A regular Yangian gate cannot be scalar on two nontrivial spins

If the gate were scalar, the order relation would make the
coupling commute with both spins separately. Its trace is zero
and its squared norm is strictly positive.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian

namespace Kpz.Yangian

variable {N : ℕ} {G : LieAlg N} {α : Type*} [Fintype α] [DecidableEq α]
    {A : Rep G α} {B : Submodule ℂ (Matrix α α ℂ)}
    {P : Module.End ℂ (Matrix α α ℂ)}

variable {γ : Type*} [Fintype γ] [DecidableEq γ] {V : Rep G γ}

lemma pairX_trace (A : Rep G α) (V : Rep G γ) : ntr (pairX A V) = 0 := by
  simp only [pairX,ntr_sum,ntr_kronecker,A.ntr_T,zero_mul,sum_const_zero]

lemma pairX_square (A : Rep G α) (V : Rep G γ) :
    ntr (pairX A V * pairX A V) = (N:ℂ)*A.cT*V.cT := by
  simp only [pairX,Finset.sum_mul,Finset.mul_sum,ntr_sum,ntr_pair,A.trace_orth,V.trace_orth]
  simp [ite_mul,mul_ite,mul_assoc]

lemma pairX_total (A : Rep G α) (V : Rep G γ) (i : Fin N) :
    adM (pairX A V) (siteL A i) + adM (pairX A V) (siteR V i) = 0 := by
  rw [pair_ad_left,pair_ad_right]
  simp only [neg_mul,neg_smul,Finset.sum_neg_distrib,neg_add_cancel]

variable [Nonempty α] [Nonempty γ]

lemma pairX_nonscalar (hn : 0 < N) (ha : 0 < A.cT) (hv : 0 < V.cT)
    (z : ℂ) : pairX A V ≠ z • 1 := by
  intro hz
  have he := pairX_trace A V
  rw [hz,ntr_smul,ntr_one,mul_one] at he
  have hs := pairX_square A V
  rw [hz,he,zero_smul,zero_mul,ntr_zero] at hs
  exact (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
    (Complex.ofReal_ne_zero.mpr ha.ne')) (Complex.ofReal_ne_zero.mpr hv.ne')) hs.symm

theorem GateAt.nonscalar {u : ℝ} {M : PairM α γ} (h : GateAt A V u M)
    (hu : Mᴴ * M = 1) (hn : 0 < N) (ha : 0 < A.cT) (hv : 0 < V.cT) :
    ∀ z : ℂ, M ≠ z • 1 := by
  intro z hz
  have he (i) : adM (pairX A V) (siteL A i) = 0 ∧ adM (pairX A V) (siteR V i) = 0 := by
    have hc := h.intertwine i
    have hx (X : PairM α γ) : X * M = M * X := by
      rw [hz,mul_smul_comm,smul_mul_assoc,one_mul,mul_one]
    rw [hx] at hc
    have ht := congrArg (fun Z => Mᴴ * Z) hc
    simp only [← Matrix.mul_assoc,hu,one_mul] at ht
    have hr : (Complex.I / 2) • adM (pairX A V) (pairY A V i) = 0 := by
      rw [sub_eq_add_neg] at ht
      have hh := add_left_cancel ht
      have hz := add_eq_zero_iff_neg_eq.mpr hh
      rw [← two_smul ℂ] at hz
      exact (smul_eq_zero.mp hz).resolve_left two_ne_zero
    have hd := (smul_eq_zero.mp hr).resolve_left (div_ne_zero Complex.I_ne_zero two_ne_zero)
    rw [pairY,map_sub] at hd
    have hs := pairX_total A V i
    have h₀ : adM (pairX A V) (siteL A i) = 0 := by
      rw [sub_eq_zero.mp hd] at hs ⊢
      rw [← two_smul ℂ] at hs
      exact (smul_eq_zero.mp hs).resolve_left two_ne_zero
    exact ⟨h₀,(sub_eq_zero.mp hd).symm.trans h₀⟩
  obtain ⟨c,hc⟩ := pair_commutant A V (pairX A V)
    (fun i => sub_eq_zero.mp (he i).1) (fun i => sub_eq_zero.mp (he i).2)
  exact pairX_nonscalar hn ha hv c hc

end Kpz.Yangian
