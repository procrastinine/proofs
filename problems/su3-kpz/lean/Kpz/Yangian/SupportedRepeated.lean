import Kpz.Yangian.SupportedRow

/-!
# A repeated supported label has highest-root mark one

At a minimal root of degree two, the eigenline condition puts the
symmetric splitting vector on the line of a single lowering. The
corresponding raising operator kills this symmetric vector, by
antisymmetry and the common degree-one norm. Its vanishing contradicts
injectivity of the symmetric product.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.SimpleRoots

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalCurrent

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K} {ρ ν : I → ℝ}
    {v : One d} {x : Matrix (Fin d) Unit ℂ}
    {f : K → ℕ} {a b c γ : J} {i j : K}
namespace SymmetricSquare

variable {T : J → J → ℂ} {z : J}

def splitting (R : RootBasis V I J) (γ : J) (u : J → ℝ) (a b : J) : ℂ :=
  ((u a:ℂ) - u b) * R.N a b γ

lemma splitting_supported (m : D.MinimalPair f γ) (u : J → ℝ) :
    Supported D f (splitting R γ u) := by
  constructor
  · intro a b
    rw [splitting,splitting,R.anti b a,Complex.ofReal_neg]
    ring
  intro a b hn
  exact (m.split a b (fun e => hn (by rw [splitting,e,Complex.ofReal_zero,mul_zero]))).1

lemma split_commutator (D : SimpleRoots R K) (h : R.N a b γ ≠ 0) (v : One d) :
    R.F a * (R.F b * v) - R.F b * (R.F a * v) = -(R.N a b γ:ℂ) • (R.F γ * v) := by
  classical
  rw [← mul_assoc,← mul_assoc,← sub_mul,← ad_apply,R.lower,Finset.sum_eq_single γ]
  · rw [neg_mul,smul_mul_assoc,neg_smul]
  · intro j _ hj
    have hz : R.N a b j = 0 := by
      by_contra hn
      exact hj (D.distinct ((RootBasis.weight_add hn).trans (RootBasis.weight_add h).symm))
    rw [hz,Complex.ofReal_zero,zero_smul]
  exact fun h => (h (mem_univ _)).elim

lemma split_line (m : D.MinimalPair f γ) (H : D.HighestWeight f v)
    (fr : RootFrame R ρ) (hc : R.Commuting) (u : I → ℝ) :
    evaluate R v (splitting R γ (R.values u)) ∈ ℂ ∙ (R.F γ * v) := by
  obtain ⟨z,hz⟩ := m.linear_relation H fr hc u
  let A (a b : J) := ((R.values u a:ℂ) * R.N a b γ) • (R.F a * (R.F b * v))
  let B (a b : J) := ((R.values u b:ℂ) * R.N a b γ) • (R.F a * (R.F b * v))
  have h₁ : (∑ a, ∑ b, A a b) ∈ ℂ ∙ (R.F γ * v) := Submodule.mem_span_singleton.mpr ⟨z,hz.symm⟩
  have h₂ : (∑ a, ∑ b, A a b) + (∑ a, ∑ b, B a b) ∈ ℂ ∙ (R.F γ * v) := by
    rw [Finset.sum_comm (f:=B),← Finset.sum_add_distrib]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [show A a b = ((R.values u a:ℂ) * R.N a b γ) • (R.F a * (R.F b * v)) from rfl,
      show B b a = ((R.values u a:ℂ) * R.N b a γ) • (R.F b * (R.F a * v)) from rfl,
      R.anti b a,Complex.ofReal_neg,mul_neg,neg_smul,← sub_eq_add_neg,← smul_sub]
    by_cases hn : R.N a b γ = 0
    · rw [hn,Complex.ofReal_zero,mul_zero,zero_smul]
      exact Submodule.zero_mem _
    rw [split_commutator D hn]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have h₃ := Submodule.sub_mem _ h₂ h₁
  rw [add_sub_cancel_left] at h₃
  have he : evaluate R v (splitting R γ (R.values u)) =
      (∑ a, ∑ b, A a b) - ∑ a, ∑ b, B a b := by
    simp only [evaluate,splitting,A,B,sub_mul,sub_smul,Finset.sum_sub_distrib]
  rw [he]
  exact Submodule.sub_mem _ h₁ h₃

lemma split_killed (m : D.MinimalPair f γ) (H : D.HighestWeight f v)
    (fr : RootFrame R ρ) (hp : ∀ a b, D.degree f a = 1 → D.degree f b = 1 →
      D.pairing f a = D.pairing f b) (u : J → ℝ) :
    R.E γ * evaluate R v (splitting R γ u) = 0 := by
  let F (a b : J) := splitting R γ u a b • (R.E γ * (R.F a * (R.F b * v)))
  have he (a b : J) : F a b = - F b a := by
    unfold F
    rw [(splitting_supported m u).symm a b]
    by_cases h : R.N a b γ = 0
    · simp [splitting,R.anti b a,h]
    obtain ⟨ha,hb⟩ := m.split a b h
    rw [H.raise_two fr ha hb m.two.ge,H.raise_two fr hb ha m.two.ge,
      R.anti b a,Complex.ofReal_neg,neg_mul,neg_neg,hp a b ha hb,neg_smul,smul_neg]
  have hs : ∑ a, ∑ b, F a b = -(∑ a, ∑ b, F a b) := by
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => he a b
  have hz : ∑ a, ∑ b, F a b = 0 :=
    (smul_eq_zero.mp (show (2:ℂ) • (∑ a, ∑ b, F a b) = 0 from by
      rw [two_smul,← eq_neg_iff_add_eq_zero]; exact hs)).resolve_left two_ne_zero
  simpa only [evaluate,Finset.mul_sum,mul_smul_comm,F] using hz

lemma split_zero (m : D.MinimalPair f γ) (H : D.HighestWeight f v)
    (fr : RootFrame R ρ) (hc : R.Commuting) (hp : 0 < f i) (u : I → ℝ) :
    evaluate R v (splitting R γ (R.values u)) = 0 := by
  have : Nonempty J := ⟨γ⟩
  have hn (a : J) (ha : D.degree f a = 1) :
      D.pairing f a = (f i:ℝ) * D.scale i := by
    obtain ⟨j,hj,hm,_⟩ := D.degree_one ha
    rw [H.unique_supported fr hc hj hp] at hm
    exact D.one_pairing ha hp hm
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp (split_line m H fr hc u)
  have ht := split_killed m H fr (fun a b ha hb => (hn a ha).trans (hn b hb).symm)
    (R.values u)
  rw [← hz,mul_smul_comm,H.raise_same fr,smul_smul] at ht
  have hq := D.degree_pos_pairing (f:=f) (a:=γ) (by rw [m.two]; omega)
  have h0 := (mul_eq_zero.mp ((smul_eq_zero.mp ht).resolve_right H.nonzero)).resolve_right
    (Complex.ofReal_ne_zero.mpr hq.ne')
  rw [h0,zero_smul] at hz
  exact hz.symm

lemma contradiction (m : D.MinimalPair f γ) (H : D.HighestWeight f v)
    (fr : RootFrame R ρ) (hc : R.Commuting) (hi : 2 ≤ f i) : False := by
  have : Nonempty J := ⟨γ⟩
  have hp : 0 < f i := by omega
  have hd (j : K) (hj : 0 < f j) : 2 ≤ f j := by
    rw [H.unique_supported fr hc hj hp]
    exact hi
  obtain ⟨j,b,hb⟩ := m.has_split fr.positive
  obtain ⟨u,hu⟩ := R.distinguish D.distinct hb
  have hA := kernel_zero H fr hd (splitting_supported m (R.values u)) (split_zero m H fr hc hp u)
  have hB := congrFun (congrFun hA (D.α j)) b
  exact mul_ne_zero (sub_ne_zero.mpr (Complex.ofReal_injective.ne hu))
    (Complex.ofReal_ne_zero.mpr hb) hB

end SymmetricSquare

/-- Without a model of a fundamental tensor factor, commuting root
operators already force a fundamental weight or a power at a node
of highest-root mark one. -/
theorem HighestWeight.direct_support [DecidableEq K] (H : D.HighestWeight f v)
    (fr : RootFrame R ρ) (hc : R.Commuting) :
    ∃ i, 0 < f i ∧ f = Pi.single i (f i) ∧ (f i = 1 ∨ D.m i D.θ = 1) := by
  have : Nonempty J := ⟨D.θ⟩
  obtain ⟨i,hi,hf⟩ := H.single_label fr hc
  refine ⟨i,hi,hf,?_⟩
  by_cases he : f i = 1
  · exact Or.inl he
  right
  by_contra hn
  have hd := D.le_degree hi D.θ
  have := D.highest i
  obtain ⟨γ,m,_⟩ := D.minimal_pair fr.positive (x:=D.θ) (f:=f) (by omega)
  exact SymmetricSquare.contradiction m H fr hc (i:=i) (by omega)

end Kpz.Yangian.SimpleRoots

