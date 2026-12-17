import Kpz.YangianRange.CompactSpace

/-!
# Splitting along an ideal

Inside an algebra of Hermitian matrices, the trace orthogonal
complement of an ideal is a commuting ideal. Decomposing the
physical generators gives two representations with the original
structure constants.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range.Compact

open Kpz.Setting Block

variable {N d m n L r o : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

variable {K J : Space d} {X Y Z : One d}

structure Stable (K J : Space d) : Prop where
  sub : J ≤ K
  fixed : ∀ X ∈ K, ∀ Y ∈ J, rot X Y ∈ J

lemma Stable.complement (hs : Stable K J) (hk : Algebra K) : Stable K (orth K J) where
  sub _ h := h.1
  fixed X hx Y hy := by
    refine ⟨hk.bracket _ hx _ hy.1,fun Z hz => ?_⟩
    rw [← neg_eq_zero,← rot_trace,hy.2 _ (hs.fixed X hx Z hz)]

variable [NeZero d]

lemma Stable.commute (hs : Stable K J) (hk : Algebra K) (hx : X ∈ J) (hy : Y ∈ orth K J) :
    Commute X Y := by
  apply (rot_zero _ _).mp
  apply hk.separate (hk.bracket X (hs.sub hx) Y hy.1)
  · rw [rot_skew]
    exact J.neg_mem (hs.fixed Y hy.1 X hx)
  exact (hs.complement hk).fixed X (hs.sub hx) Y hy

lemma Stable.unique (hs : Stable K J) (hk : Algebra K) {A B : One d}
    (hx : X ∈ J) (hy : Y ∈ orth K J) (ha : A ∈ J) (hb : B ∈ orth K J)
    (h : X + Y = A + B) : X = A := by
  have he : X - A = B - Y := by exact sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm _ _))
  exact sub_eq_zero.mp (hk.separate (K.sub_mem (hs.sub hx) (hs.sub ha)) (J.sub_mem hx ha)
    (by rw [he];exact (orth K J).sub_mem hb hy))

structure Decomposition (V : Rep G (Fin d)) (P Q : Fin N → One d) : Prop where
  herm : ∀ a, (P a)ᴴ = P a
  herm' : ∀ a, (Q a)ᴴ = Q a
  add : ∀ a, P a + Q a = V.T a
  orthogonal : ∀ a b, ntr (P a * Q b) = 0
  comm : ∀ a b, Commute (P a) (Q b)
  act : ∀ a b, rot (P a) (P b) = ∑ i, G.f a b i • P i
  act' : ∀ a b, rot (Q a) (Q b) = ∑ i, G.f a b i • Q i

theorem Stable.decompose (hs : Stable K J) (hk : Algebra K) (hv : ∀ a, V.T a ∈ K) :
    ∃ P Q, Decomposition V P Q ∧ (∀ a, P a ∈ J) ∧ ∀ a, Q a ∈ orth K J := by
  choose P hp Q hq h using fun i => hk.split hs.sub (hv i)
  have hc (a b) := hs.commute hk (hp a) (hq b)
  have ht (a b) :
      rot (P a) (P b) + rot (Q a) (Q b) =
        (∑ i, G.f a b i • P i) + ∑ i, G.f a b i • Q i := by
    have hu := rot_T V a b
    simp_rw [← h,rot_add,map_add,(rot_zero _ _).mpr (hc a b),
      (rot_zero _ _).mpr (hc b a).symm,add_zero,zero_add,smul_add,Finset.sum_add_distrib] at hu
    exact hu
  have hf (a b) := hs.unique hk (hs.fixed _ (hs.sub (hp a)) _ (hp b))
    ((hs.complement hk).fixed _ (hq a).1 _ (hq b))
    (J.sum_mem (fun i _ => J.smul_mem (G.f a b i) (hp i)))
    ((orth K J).sum_mem (fun i _ => (orth K J).smul_mem (G.f a b i) (hq i))) (ht a b)
  exact ⟨P,Q,⟨fun a => hk.herm _ (hs.sub (hp a)),fun a => hk.herm _ (hq a).1,h,
    fun a b => (hq b).2 _ (hp a),hc,hf,fun a b => by
      have he := ht a b
      rw [hf a b] at he
      exact add_left_cancel he⟩,hp,hq⟩

end Kpz.Yangian.Range.Compact
