import Kpz.ThermalCurrent.VertexRayScores

/-!
# Root data for the auxiliary chain of highest-root powers

The three possible additions to jθ are ν, τ and ν−θ. In the
exceptional examples ν is the highest short root. Testing dominance
only on the roots perpendicular to θ makes this a single finite test
for all j.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Kpz.ThermalVertex Kpz.ThermalRegister

variable {I I₀ L J : Type} [Fintype I] [Fintype I₀] [Fintype L] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {Γ : LongRoots I L} {Γ₀ : LongRoots I₀ L}
    {U : RootBasis V L J} {W : Rep G (Fin n)} {R : RootBasis W L J}

open Branching
open scoped ComplexOrder

namespace ShortRoot

variable {η ξ μ : L → ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ} {z w : Matrix Unit (Fin d) ℂ}


variable {E F : One d} {u : L → ℝ} {i j k p : J} {y : Matrix (Fin d) Unit ℂ}


variable {θ ν τ : L → ℝ} {h : ℝ} {r m' : ℕ}

/-- The roots in the direction θ define the auxiliary powers. On the
site of highest weight ν only three shifts pass the Levi inequalities. -/
structure Chain (U : RootBasis V L J) (ρ θ ν τ : L → ℝ) (h : ℝ) : Prop where
  frame : RootFrame U ρ
  pos : 3 ≤ h
  highest : ∃ i, U.rootWeight i = θ
  longest : ∀ i, U.rootWeight i ⬝ᵥ U.rootWeight i ≤ 2
  dominant : ∀ i, 0 ≤ θ ⬝ᵥ U.rootWeight i
  norm : θ ⬝ᵥ θ = 2
  cas : rootCasimir ρ θ = 2*h
  site : Shortest U ν
  left : θ ⬝ᵥ ν = 1
  middle : θ ⬝ᵥ τ = 0
  correction : 3*(rootCasimir ρ ν - rootCasimir ρ τ) = 2*h
  generates : ∀ k, θ ⬝ᵥ U.rootWeight k = 0 ∨ ν ⬝ᵥ ν < U.rootWeight k ⬝ᵥ U.rootWeight k ∨
    ∃ i j, U.rootWeight k = U.rootWeight i + U.rootWeight j
  survives : ∀ η, U.rootOrZero η → η ≠ 0 → η ⬝ᵥ η ≤ ν ⬝ᵥ ν →
    (∀ k, θ ⬝ᵥ U.rootWeight k = 0 → 0 ≤ U.rootWeight k ⬝ᵥ η) →
    η = ν ∨ η = τ ∨ η = ν - θ

namespace Data

variable (D : Data r m')

def value (a : Label r) : ℤ :=
  D.inner a a + ∑ i, D.inner (1,i) a

/-- An integer test for the auxiliary direction. The last alternative
in `survives` exhibits a negative simple coordinate in the Levi algebra. -/
structure Raising (p : Fin r) (q : ℕ) (a b : Label r) : Prop where
  pos : 3 ≤ q
  longest : ∀ i, D.gram i i ≤ 2*D.scale
  dominant : ∀ i, 0 ≤ D.gram p i
  norm : D.gram p p = 2*D.scale
  cas : D.value (1,p) = 2*q*D.scale
  left : D.gram p D.highest = D.scale
  middle : D.inner (1,p) a = 0
  correction : 3*(D.value D.site - D.value a) = 2*q*D.scale
  subtract : D.differenceSq D.site b (1,p) = 0
  generates : ∀ k, D.gram p k = 0 ∨ D.gram D.highest D.highest < D.gram k k ∨
      ∃ i j, D.split k i j
  survives : ∀ i s, D.gram i i = D.gram D.highest D.highest →
    signed i s = D.site ∨ signed i s = a ∨ signed i s = b ∨
    ∃ k, D.gram p k = 0 ∧ D.inner (1,k) (signed i s) < 0

variable {D} {e : Fin r ≃ J} (P : D.Path) (hu : D.Realized U e)
    (H : RootFrame U ρ) {p : Fin r} {q : ℕ} {a b : Label r}
    (hR : D.Raising p q a b)

include hu H in
lemma Realized.value (c : Label r) :
    (D.scale:ℝ) * rootCasimir ρ (vector U e c) = D.value c := by
  rw [rootCasimir,mul_add,hu.inner,Data.value,Int.cast_add,Int.cast_sum]
  congr 1
  simp_rw [← hu.inner,vector_root]
  rw [← Finset.mul_sum,← sum_dotProduct,Equiv.sum_comp e U.rootWeight,
    H.half,smul_dotProduct,smul_eq_mul]

include hu H P hR

theorem Raising.chain : Chain U ρ (U.rootWeight (e p)) (D.root U e) (vector U e a) q := by
  refine ⟨H,by exact_mod_cast hR.pos,⟨e p,rfl⟩,?_,?_,?_,?_,hu.shortest P,?_,?_,?_,?_,?_⟩
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    apply le_of_mul_le_mul_left _ (positive P)
    rw [hu,mul_comm]
    exact_mod_cast hR.longest i
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    apply nonneg_of_mul_nonneg_right _ (positive P)
    rw [hu]
    exact_mod_cast hR.dominant i
  · apply mul_left_cancel₀ (positive P).ne'
    rw [hu,mul_comm]
    exact_mod_cast hR.norm
  · apply mul_left_cancel₀ (positive P).ne'
    rw [← vector_root p,hu.value H,mul_comm]
    exact_mod_cast hR.cas
  · apply mul_left_cancel₀ (positive P).ne'
    rw [root,hu,mul_one]
    exact_mod_cast hR.left
  · apply mul_left_cancel₀ (positive P).ne'
    rw [← vector_root p,hu.inner,mul_zero]
    exact_mod_cast hR.middle
  · apply mul_left_cancel₀ (positive P).ne'
    rw [mul_left_comm,mul_sub,← vector_site,hu.value H,hu.value H,mul_comm (D.scale:ℝ)]
    exact_mod_cast hR.correction
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rcases hR.generates i with h₁|h₁|⟨k,l,h₁⟩
    · exact Or.inl ((mul_eq_zero.mp (by rw [hu,h₁,Int.cast_zero] :
        (D.scale:ℝ) * (U.rootWeight (e p) ⬝ᵥ U.rootWeight (e i)) = 0)).resolve_left
        (positive P).ne')
    · refine .inr (.inl (lt_of_mul_lt_mul_left ?_ (positive P).le))
      rw [root,hu,hu]
      exact_mod_cast h₁
    exact .inr (.inr ⟨e k,e l,hu.splits P h₁⟩)
  intro η hr hn hl hd
  obtain ⟨i,s,he⟩ : ∃ i s, η = vector U e (signed i s) := by
    rcases hr with hz|⟨j,hj⟩|⟨j,hj⟩
    · exact (hn hz).elim
    · obtain ⟨i,rfl⟩ := e.surjective j
      exact ⟨i,true,by simpa [vector_sign] using hj⟩
    obtain ⟨i,rfl⟩ := e.surjective j
    exact ⟨i,false,by simpa [vector_sign] using hj⟩
  have hg : D.gram i i = D.gram D.highest D.highest := by
    apply le_antisymm _ (P.least i)
    have ht : (D.gram i i : ℝ) ≤ D.gram D.highest D.highest := by
      rw [← hu,← hu]
      refine mul_le_mul_of_nonneg_left ?_ (positive P).le
      rw [he,vector_sign] at hl
      cases s <;> simpa [root] using hl
    exact_mod_cast ht
  rw [he]
  rcases hR.survives i s hg with he'|he'|he'|⟨k,hk,h₀⟩
  · exact Or.inl (by rw [he',vector_site])
  · exact Or.inr (Or.inl (by rw [he']))
  · have ht := hu.addition P hR.subtract
    rw [vector_site,vector_root] at ht
    exact Or.inr (Or.inr (by rw [he',ht,add_sub_cancel_right]))
  have h₀' : (D.inner (1,k) (signed i s):ℝ) < 0 := by exact_mod_cast h₀
  rw [← hu.inner,vector_root,← he] at h₀'
  exact (h₀'.not_ge (mul_nonneg (positive P).le (hd (e k)
    ((mul_eq_zero.mp (by rw [hu,hk,Int.cast_zero] :
      (D.scale:ℝ) * (U.rootWeight (e p) ⬝ᵥ U.rootWeight (e k)) = 0)).resolve_left
      (positive P).ne')))).elim

end Data
end ShortRoot
end Kpz.ThermalCurrent
