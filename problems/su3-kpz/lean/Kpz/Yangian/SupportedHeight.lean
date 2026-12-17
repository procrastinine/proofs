import Kpz.Yangian.HighestRoot
import Kpz.Yangian.HighestFunctional
import Kpz.ThermalCurrent.VertexPowerFrame

/-!
# Height and the grading by supported nodes

The coefficients of a root in the simple basis are restrictions of
Cartan functionals. In particular one may use their sum over supported
nodes as a grading in every commuting root operator.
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

def height (D : SimpleRoots R K) (a : J) : ℕ := ∑ i, D.m i a

lemma height_add (D : SimpleRoots R K) (h : R.N a b c ≠ 0) :
    D.height c = D.height a + D.height b := by
  simp only [height,D.sum _ _ _ h,Finset.sum_add_distrib]

lemma height_one (D : SimpleRoots R K) (i : K) : D.height (D.α i) = 1 := by
  rw [height,Finset.sum_eq_single i]
  · exact D.self i
  · exact fun j _ hj => D.other j i hj
  exact fun h => (h (mem_univ i)).elim

lemma height_pos (D : SimpleRoots R K) (a : J) : 0 < D.height a := by
  by_contra! h
  have hm (j : K) : D.m j a = 0 := Nat.eq_zero_of_le_zero ((Finset.single_le_sum
    (f:=fun i => D.m i a) (fun i _ => Nat.zero_le _) (mem_univ j)).trans h)
  have hz := D.coordinates a
  simp only [hm,Nat.cast_zero,zero_smul,Finset.sum_const_zero] at hz
  obtain ⟨i,hi⟩ := R.nonzero a
  exact hi (congrFun hz i)

lemma simple_or_lower (D : SimpleRoots R K) (hV : 0 < V.cT) (a : J) :
    (∃ i, a = D.α i) ∨ ∃ i b, R.N (D.α i) b a ≠ 0 := by
  classical
  have hp := R.root_length a
  rw [D.coordinates a] at hp
  rw [R.values_sum] at hp
  simp only [R.values_smul] at hp
  obtain ⟨i,hi⟩ : ∃ i, 0 < D.m i a ∧ 0 < R.values (R.rootWeight (D.α i)) a := by
    by_contra! hn
    apply hp.not_ge
    refine Finset.sum_nonpos fun i _ => ?_
    by_cases he : D.m i a = 0
    · rw [he,Nat.cast_zero,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hn i (Nat.pos_of_ne_zero he))
  by_cases h : D.height a ≤ 1
  · left
    refine ⟨i,D.distinct ?_⟩
    have he (j : K) (hj : j ≠ i) : D.m j a = 0 := by
      have ht := Finset.sum_le_sum_of_subset_of_nonneg
        (f:=fun j => D.m j a) (Finset.subset_univ ({j,i} : Finset K))
        (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair hj] at ht
      have := ht.trans h
      have := hi.1
      omega
    have hf : D.m i a = 1 := le_antisymm
      ((Finset.single_le_sum (f:=fun j => D.m j a)
        (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h) hi.1
    rw [D.coordinates a,Finset.sum_eq_single i]
    · rw [hf,Nat.cast_one,one_smul]
    · exact fun j _ hj => by rw [he j hj,Nat.cast_zero,zero_smul]
    exact fun h => (h (mem_univ i)).elim
  right
  refine ⟨i,RootBasis.sub_of_positive hV (D.faithful _) (D.faithful _) hi.2
    (g:=fun j => D.height j) ?_ (fun _ => Nat.cast_nonneg _) ?_⟩
  · intro j k l he
    dsimp only
    rw [D.height_add he,Nat.cast_add]
  rw [D.height_one]
  exact_mod_cast lt_of_not_ge h

lemma independent (D : SimpleRoots R K) (fr : RootFrame R ρ) :
    LinearIndependent ℝ (fun i => R.rootWeight (D.α i)) := by
  obtain ⟨u,hu⟩ := fr.chamber
  let A : LinearMap.BilinForm ℝ (I → ℝ) := dotProductBilin ℝ ℝ
  have hp : A.toQuadraticMap.PosDef := by
    intro x hx
    change 0 < x ⬝ᵥ x
    exact lt_of_le_of_ne (Finset.sum_nonneg fun a _ => mul_self_nonneg (x a))
      (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
  exact A.linearIndependent_of_pairwise_le_zero hp (A u) _
    (fun i => hu _) (fun _ _ hij => D.obtuse _ _ hij)

lemma values_of_labels (D : SimpleRoots R K) (fr : RootFrame R ρ) (u : K → ℝ) :
    ∃ w, ∀ j, R.values w j = ∑ i, (D.m i j : ℝ) * u i := by
  classical
  let F := Fintype.linearCombination ℝ (fun i => R.rootWeight (D.α i))
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective F
    (LinearMap.ker_eq_bot.mpr (D.independent fr).fintypeLinearCombination_injective)
  let e (a : I) : I → ℝ := Pi.single a (1:ℝ)
  refine ⟨fun a => L (e a) ⬝ᵥ u,fun j => ?_⟩
  have he : ∑ a, R.w a j • e a = R.rootWeight j := by
    funext a
    simp [e,Pi.single_apply,Finset.sum_apply,RootBasis.rootWeight]
  have hl : L (R.rootWeight j) = fun i => (D.m i j:ℝ) := by
    rw [D.coordinates j]
    exact DFunLike.congr_fun hL (fun i => (D.m i j:ℝ))
  change (∑ a, (L (e a) ⬝ᵥ u) * R.w a j) = (fun i => (D.m i j:ℝ)) ⬝ᵥ u
  rw [← hl,← he,map_sum,sum_dotProduct]
  exact Finset.sum_congr rfl fun a _ => by
    rw [map_smul,smul_dotProduct,smul_eq_mul,mul_comm]

lemma values_node (D : SimpleRoots R K) (fr : RootFrame R ρ) (i : K) :
    ∃ w, ∀ a, R.values w a = (D.m i a : ℝ) := by
  classical
  obtain ⟨w,hw⟩ := D.values_of_labels fr (Pi.single i 1)
  exact ⟨w,fun a => by simpa [Pi.single_apply] using hw a⟩

def degree (D : SimpleRoots R K) (f : K → ℕ) (a : J) : ℕ :=
  ∑ i, if 0 < f i then D.m i a else 0

lemma degree_add (D : SimpleRoots R K) (f : K → ℕ) (h : R.N a b c ≠ 0) :
    D.degree f c = D.degree f a + D.degree f b := by
  rw [degree,degree,degree,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp [D.sum _ _ _ h]

lemma le_degree (D : SimpleRoots R K) (hi : 0 < f i) (a : J) :
    D.m i a ≤ D.degree f a := by
  unfold degree
  apply le_trans _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  simp [hi]

lemma degree_values (D : SimpleRoots R K) (fr : RootFrame R ρ) (f : K → ℕ) :
    ∃ w, ∀ a, R.values w a = (D.degree f a:ℝ) := by
  obtain ⟨w,hw⟩ := D.values_of_labels fr (fun i => if 0 < f i then 1 else 0)
  exact ⟨w,fun a => by simp only [hw,degree,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,
    mul_ite,mul_one,mul_zero]⟩

end Kpz.Yangian.SimpleRoots

