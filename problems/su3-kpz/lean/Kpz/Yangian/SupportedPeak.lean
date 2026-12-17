import Kpz.Yangian.SupportedTensor

/-!
# A highest vector in a nonzero kernel

A raising step strictly decreases the maximal total height of the
nonzero coefficients. At a tensor killed by all such steps, a row of
least height must correspond to a simple root.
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

def Below (D : SimpleRoots R K) (T : J → J → ℂ) (n : ℕ) :=
  ∀ a b, n ≤ D.height a + D.height b → T a b = 0

lemma below_exists (D : SimpleRoots R K) (T : J → J → ℂ) : ∃ n, Below D T n := by
  have : Nonempty J := ⟨D.θ⟩
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ D.height Finset.univ_nonempty
  refine ⟨2 * D.height a + 1,fun i j hij => ?_⟩
  have := ha i (mem_univ i)
  have := ha j (mem_univ j)
  omega

lemma Below.positive {n : ℕ} (h : Below D T n) (hn : T ≠ 0) : 0 < n := by
  by_contra! hz
  exact hn (funext fun a => funext fun b => h a b (by omega))

lemma Below.move_down {n : ℕ} (h : Below D T n) (z : J) : Below D (move R z T) (n-1) := by
  have hp := D.height_pos z
  intro a b hab
  rw [move]
  have h₁ (k : J) : (R.N z a k:ℂ) * T k b = 0 := by
    by_cases he : R.N z a k = 0
    · rw [he,Complex.ofReal_zero,zero_mul]
    rw [h k b (by have := D.height_add he; omega),mul_zero]
  have h₂ (k : J) : (R.N z b k:ℂ) * T a k = 0 := by
    by_cases he : R.N z b k = 0
    · rw [he,Complex.ofReal_zero,zero_mul]
    rw [h a k (by have := D.height_add he; omega),mul_zero]
  simp only [h₁,h₂,Finset.sum_const_zero,add_zero]

structure Peak (D : SimpleRoots R K) (f : K → ℕ) (T : J → J → ℂ) : Prop
    extends Supported D f T where
  nonzero : T ≠ 0
  highest : ∀ z, D.degree f z = 0 → move R z T = 0

theorem peak (H : D.HighestWeight f v) (h : Supported D f T)
    (ht : evaluate R v T = 0) (hn : T ≠ 0) :
    ∃ A, Peak D f A ∧ evaluate R v A = 0 := by
  classical
  let P (n : ℕ) := ∃ A, Supported D f A ∧ evaluate R v A = 0 ∧ A ≠ 0 ∧ Below D A n
  obtain ⟨n,hb⟩ := below_exists D T
  have he : ∃ n, P n := ⟨n,T,h,ht,hn,hb⟩
  obtain ⟨A,ha,h₀,hne,hd⟩ := Nat.find_spec he
  refine ⟨A,⟨ha,hne,fun z hz => ?_⟩,h₀⟩
  by_contra h'
  exact Nat.find_min he (Nat.sub_lt (hd.positive hne) (by decide : 0 < 1))
    ⟨_,ha.move_supported hz,ha.stable H hz h₀,h',hd.move_down z⟩

lemma Peak.previous (p : Peak D f T) (ht : T a b ≠ 0)
    {k : J} (hz : D.degree f z = 0) (he : R.N z k a ≠ 0) :
    ∃ c, T k c ≠ 0 := by
  classical
  by_contra! hn
  have hh : move R z T k b = 0 := congrFun (congrFun (p.highest z hz) k) b
  rw [move,Finset.sum_eq_single a] at hh
  · simp only [hn,mul_zero,Finset.sum_const_zero,add_zero] at hh
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr he) ht hh
  · intro j _ hj
    have hz : R.N z k j = 0 := by
      by_contra h
      exact hj (D.distinct ((RootBasis.weight_add h).trans (RootBasis.weight_add he).symm))
    rw [hz,Complex.ofReal_zero,zero_mul]
  exact fun h => (h (mem_univ _)).elim

lemma Peak.simple (p : Peak D f T) (hV : 0 < V.cT) :
    ∃ i b, T (D.α i) b ≠ 0 := by
  classical
  let A := Finset.univ.filter fun a => ∃ b, T a b ≠ 0
  obtain ⟨a,ha,hm⟩ := Finset.exists_min_image A D.height (by
    obtain ⟨a,ha⟩ := Function.ne_iff.mp p.nonzero
    obtain ⟨b,hb⟩ := Function.ne_iff.mp ha
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,b,hb⟩⟩)
  obtain ⟨b,hb⟩ := (mem_filter.mp ha).2
  have no (z k : J) (hz : D.degree f z = 0) (he : R.N z k a ≠ 0) : False := by
    obtain ⟨c,hc⟩ := p.previous hb hz he
    have ht := hm k (mem_filter.mpr ⟨mem_univ _,c,hc⟩)
    rw [D.height_add he] at ht
    have := D.height_pos z
    omega
  rcases D.simple_or_lower hV a with ⟨i,rfl⟩|⟨i,k,he⟩
  · exact ⟨i,b,hb⟩
  have ht := p.degree _ _ hb
  rw [D.degree_add f he] at ht
  by_cases hz : D.degree f k = 0
  · exact (no _ _ hz (anti_ne R he)).elim
  exact (no _ _ (by omega) he).elim

lemma Peak.supported_simple (p : Peak D f T) (hV : 0 < V.cT) :
    ∃ i b, 0 < f i ∧ T (D.α i) b ≠ 0 := by
  obtain ⟨i,b,hb⟩ := p.simple hV
  obtain ⟨j,hj,hm,_⟩ := D.degree_one (p.degree _ _ hb)
  have he : j = i := by
    by_contra h
    rw [D.other j i h] at hm
    contradiction
  exact ⟨i,b,he ▸ hj,hb⟩

end SymmetricSquare

end Kpz.Yangian.SimpleRoots

