module

public import Squeezing.WardSupport

@[expose] public section

/-!
# Local interactions with separate global and per-site bounds
-/

noncomputable section
namespace Squeezing.Ward
open Filter
open scoped Topology

open TowerIdentity ChainOperators

variable {N k l : ℕ} {A B H : Op N} {J K T U C R : ℝ}

/-- A decomposition into terms on at most k sites. The total norm
incident to any site is at most J, while T controls the whole sum.
These bounds refer to the sums of the individual term norms. -/
structure Expansion (A : Op N) (k : ℕ) (J T : ℝ) : Prop where
  positive : 0 ≤ J
  parts : ∃ (ι : Type) (_ : Fintype ι) (X : ι → Op N) (S : ι → Finset (Fin N)),
    A = ∑ i, X i ∧ (∀ i, Supported (S i) (X i)) ∧ (∀ i, (S i).card ≤ k) ∧
    (∀ i, (S i).Nonempty) ∧ OnSite S (fun i => ‖X i‖) J ∧ (∑ i, ‖X i‖) ≤ T

namespace Expansion

theorem bound (a : Expansion A k J T) : 0 ≤ T := by
  obtain ⟨_,_,X,_,_,_,_,_,_,ht⟩ := a.parts
  exact (Finset.sum_nonneg fun i _ => norm_nonneg (X i)).trans ht

theorem of_sum {ι : Type} [Fintype ι] (X : ι → Op N)
    (S : ι → Finset (Fin N)) (hx : ∀ i, Supported (S i) (X i))
    (hk : ∀ i, (S i).card ≤ k) (hne : ∀ i, (S i).Nonempty)
    (hJ : 0 ≤ J) (hj : OnSite S (fun i => ‖X i‖) J) (ht : ∑ i, ‖X i‖ ≤ T) :
    Expansion (∑ i, X i) k J T :=
  ⟨hJ,ι,inferInstance,X,S,rfl,hx,hk,hne,hj,ht⟩

theorem of_site {ι : Type} [Fintype ι] (X : ι → Op N)
    (S : ι → Finset (Fin N)) (hx : ∀ i, Supported (S i) (X i))
    (hk : ∀ i, (S i).card ≤ k) (hne : ∀ i, (S i).Nonempty)
    (hJ : 0 ≤ J) (hj : OnSite S (fun i => ‖X i‖) J) :
    Expansion (∑ i, X i) k J (J*N) :=
  of_sum X S hx hk hne hJ hj (hj.total (fun _ => norm_nonneg _) hne)

theorem grow (a : Expansion A k J T) (hk : k ≤ l) (hj : J ≤ K) (ht : T ≤ U) :
    Expansion A l K U := by
  obtain ⟨ι,hι,X,S,ha,hx,hk',hne,hj',ht'⟩ := a.parts
  exact ⟨a.positive.trans hj,ι,hι,X,S,ha,hx,fun i => (hk' i).trans hk,hne,
    fun x => (hj' x).trans hj,ht'.trans ht⟩

theorem interaction (a : Expansion A k J T) : Interaction A k J := by
  obtain ⟨_,_,X,S,ha,hx,hk,hne,hj,_⟩ := a.parts
  rw [ha]
  exact Interaction.of_sum X S _ hx (fun _ => le_rfl) hk hne a.positive hj

theorem total (a : Expansion A k J T) (F : Op N →+ Op N)
    {b : ℝ} (hb : 0 ≤ b) (hf : Test F k b) : ‖F A‖ ≤ b*T := by
  obtain ⟨_,_,X,S,ha,hx,hk,_,_,ht⟩ := a.parts
  rw [ha,map_sum]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hf _ _ (hx i) (hk i))).trans ?_
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ht hb

theorem norm (a : Expansion A k J T) : ‖A‖ ≤ T := by
  simpa using! a.total _ zero_le_one (id_test N k)

theorem smul (a : Expansion A k J T) (c : ℂ) : Expansion (c • A) k (‖c‖*J) (‖c‖*T) := by
  obtain ⟨ι,hι,X,S,ha,hx,hk,hne,hj,ht⟩ := a.parts
  rw [ha,Finset.smul_sum]
  apply of_sum _ S (fun i => .smul c (hx i)) hk hne (mul_nonneg (norm_nonneg _) a.positive)
  · intro x
    have h := mul_le_mul_of_nonneg_left (hj x) (norm_nonneg c)
    simp only [Finset.mul_sum,mul_ite,mul_zero] at h
    simpa only [norm_smul] using h
  · simp only [norm_smul,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

theorem add (a : Expansion A k J T) (b : Expansion B k K U) :
    Expansion (A+B) k (J+K) (T+U) := by
  obtain ⟨ι,hι,X,S,ha,hx,hk,hne,hj,ht⟩ := a.parts
  obtain ⟨ν,hν,Y,R,hb,hy,hl,hne',hj',ht'⟩ := b.parts
  refine ⟨add_nonneg a.positive b.positive,ι ⊕ ν,inferInstance,Sum.elim X Y,Sum.elim S R,
    ?_,?_,?_,?_,?_,?_⟩
  · simp [Fintype.sum_sum_type,ha,hb]
  · rintro (i|j)
    · exact hx i
    · exact hy j
  · rintro (i|j)
    · exact hk i
    · exact hl j
  · rintro (i|j)
    · exact hne i
    · exact hne' j
  · intro x
    rw [Fintype.sum_sum_type]
    exact add_le_add (hj x) (hj' x)
  · rw [Fintype.sum_sum_type]
    exact add_le_add ht ht'

end Expansion

/-- Normalization by R allows a measurement of a subset of the sites. -/
def Fluctuation (A : Op N) (k : ℕ) (C R : ℝ) := Expansion A k (C/R) (C*R)

theorem Fluctuation.interaction (a : Fluctuation A k C R) : Interaction A k (C/R) :=
  Expansion.interaction a

theorem Fluctuation.total (a : Fluctuation A k C R) (F : Op N →+ Op N)
    {b : ℝ} (hb : 0 ≤ b) (hf : Test F k b) : ‖F A‖ ≤ b*(C*R) :=
  Expansion.total a F hb hf

theorem Fluctuation.norm (a : Fluctuation A k C R) : ‖A‖ ≤ C*R :=
  Expansion.norm a

theorem Fluctuation.positive (a : Fluctuation A k C R) (hr : 0 < R) : 0 ≤ C :=
  nonneg_of_mul_nonneg_left (Expansion.bound a) hr

end Squeezing.Ward
