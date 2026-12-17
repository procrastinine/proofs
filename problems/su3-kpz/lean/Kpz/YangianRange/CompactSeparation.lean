import Kpz.YangianRange.CompactIdeal

/-!
# An irreducible simple action cannot split

If the generators split into two commuting families P and Q,
the sum of their pairwise products commutes with the physical
representation. Orthogonality makes this scalar vanish. Pair it
with an individual product. Schur's lemma on the adjoint makes
the norm of every product vanish, so one family is identically
zero.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range.Compact

open Kpz.Setting Block

variable {N d m n L r o : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

variable {P Q : Fin N → One d}

lemma contraction (hp : ∀ a b, rot (V.T a) (P b) = ∑ i, G.f a b i • P i)
    (hq : ∀ a b, rot (V.T a) (Q b) = ∑ i, G.f a b i • Q i) :
    ∃ c : ℂ, (∑ i, P i * Q i) = c • 1 := by
  apply V.irred
  intro a
  apply Commute.symm
  apply (rot_zero _ _).mp
  simp only [map_sum,rot_mul,hp,hq,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,
    mul_smul_comm,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => G.f a i j • (P j * Q i))]
  apply neg_eq_iff_add_eq_zero.mp
  rw [← Finset.sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact sum_congr rfl fun j _ => by rw [G.f_anti23 a j i,neg_smul,neg_neg]

namespace Decomposition

variable (h : Decomposition V P Q)
include h

lemma left (a b : Fin N) : rot (V.T a) (P b) = ∑ i, G.f a b i • P i := by
  rw [← h.add,rot_add,(rot_zero _ _).mpr (h.comm b a).symm,add_zero,h.act]

lemma right (a b : Fin N) : rot (V.T a) (Q b) = ∑ i, G.f a b i • Q i := by
  rw [← h.add,rot_add,(rot_zero _ _).mpr (h.comm a b),zero_add,h.act']

lemma cancel [NeZero d] : (∑ i, P i * Q i) = 0 := by
  obtain ⟨c,hc⟩ := contraction h.left h.right
  have ht := congrArg ntr hc
  simp only [ntr_sum,h.orthogonal,Finset.sum_const_zero,ntr_smul,ntr_one,mul_one] at ht
  rw [hc,← ht,zero_smul]

lemma invariant {X : One d} (hx : ∀ a, Commute (P a) X) (a i j : Fin N) :
    (∑ b, G.f a i b * (ntr (P b * P j * X)).re) +
     ∑ b, G.f a j b * (ntr (P i * P b * X)).re = 0 := by
  have ht : ntr (rot (P a) (P i * P j) * X) = 0 := by
    rw [rot_trace,(rot_zero _ _).mpr (hx _),mul_zero,ntr_zero,neg_zero]
  rw [rot_mul,h.act,h.act] at ht
  have hh := congrArg Complex.re ht
  simpa only [add_mul,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    ntr_add,ntr_sum,← Complex.coe_smul,ntr_smul,Complex.add_re,Complex.re_sum,
    Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,Complex.zero_re] using hh

lemma diagonal {X : One d} (hx : ∀ a, Commute (P a) X) :
    ∃ c : ℝ, ∀ i j, (ntr (P i * P j * X)).re = if i=j then c else 0 := by
  let M := Matrix.of fun i j => (ntr (P i * P j * X)).re
  have he (a : Fin N) : M * fr G a = fr G a * M := by
    ext i j
    simp only [Matrix.mul_apply,fr,M,of_apply]
    have ht := h.invariant hx a i j
    rw [add_comm,← eq_neg_iff_add_eq_zero,← Finset.sum_neg_distrib] at ht
    simp_rw [mul_comm _ (G.f a j _)]
    rw [ht]
    exact sum_congr rfl fun b _ => by rw [G.f_anti23 a i b,neg_mul,neg_neg]
  obtain ⟨c,hc⟩ := real_schur he
  exact ⟨c,fun i j => by
    change M i j = _
    rw [hc,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]⟩


lemma products [NeZero d] (i j : Fin N) : P i * Q j = 0 := by
  have he (a b : Fin N) : P a * Q j * (P b * Q b) = P a * P b * (Q j * Q b) := by
    rw [← mul_assoc,mul_assoc (P a),← (h.comm b j).eq]
    simp only [mul_assoc]
  have hz : (ntr (P j * Q j * ∑ b, P b * Q b)).re = 0 := by
    rw [h.cancel,mul_zero,ntr_zero,Complex.zero_re]
  rw [Finset.mul_sum,ntr_sum,Complex.re_sum,Fintype.sum_eq_single j] at hz
  · rw [he] at hz
    obtain ⟨c,hc⟩ := h.diagonal (fun a => (h.comm a j).mul_right (h.comm a j))
    rw [hc,ite_eq_left rfl] at hz
    apply eq_zero_of_re_ntr_conjTranspose_mul_self
    rw [conjTranspose_mul,h.herm,h.herm',← (h.comm i j).eq,← mul_assoc,
      mul_assoc (P i),← (h.comm i j).eq,← mul_assoc,mul_assoc (P i * P i),
      hc,ite_eq_left rfl,hz]
  intro b hb
  obtain ⟨c,hc⟩ := h.diagonal (fun a => (h.comm a j).mul_right (h.comm a b))
  rw [he,hc,ite_eq_right_iff.mpr (fun e => (hb e.symm).elim)]

theorem one_zero [NeZero d] : (∀ a, P a = 0) ∨ ∀ a, Q a = 0 := by
  obtain ⟨c,hc⟩ := contraction h.left h.left
  by_cases he : c = 0
  · left
    intro a
    have ht := congrArg (fun X => (ntr X).re) hc
    simp only [he,zero_smul,ntr_zero,Complex.zero_re,ntr_sum,Complex.re_sum] at ht
    apply eq_zero_of_re_ntr_conjTranspose_mul_self
    rw [h.herm]
    exact (Finset.single_le_sum (f:=fun i => (ntr (P i * P i)).re)
      (fun i _ => by simpa only [h.herm] using re_ntr_conjTranspose_mul_self_nonneg (P i))
      (mem_univ a)).trans ht.le
  right
  intro a
  apply (smul_eq_zero_iff_right he).mp
  have e := congrArg (· * Q a) hc
  simp only [Finset.sum_mul,mul_assoc,h.products,mul_zero,Finset.sum_const_zero,
    smul_mul_assoc,one_mul] at e
  exact e.symm

end Decomposition

variable [NeZero d] {K J : Space d}

lemma Algebra.central (hk : Algebra K) {X : One d} (hx : X ∈ K)
    (hc : ∀ a, Commute X (V.T a)) : X = 0 := by
  obtain ⟨z,h⟩ := V.irred X fun a => (hc a).eq
  have ht := hk.trace _ hx
  rw [h,ntr_smul,ntr_one,mul_one] at ht
  rw [h,ht,zero_smul]

theorem Algebra.simple (hk : Algebra K) (hv : ∀ a, V.T a ∈ K)
    (hs : Stable K J) : J = ⊥ ∨ J = K := by
  obtain ⟨P,Q,h,hp,hq⟩ := hs.decompose hk hv
  rcases h.one_zero with hl | hr
  · left
    apply bot_unique
    intro X hx
    apply (Submodule.mem_bot ℝ).mpr
    apply hk.central (V:=V) (hs.sub hx)
    intro a
    rw [← h.add,hl,zero_add]
    exact hs.commute hk hx (hq a)
  right
  apply le_antisymm hs.sub
  intro X hx
  obtain ⟨Y,hy,Z,hz,he⟩ := hk.split hs.sub hx
  have hh : Z = 0 := by
    apply hk.central (V:=V) hz.1
    intro a
    rw [← h.add,hr,add_zero]
    exact (hs.commute hk (hp a) hz).symm
  rwa [← he,hh,add_zero]

end Kpz.Yangian.Range.Compact
