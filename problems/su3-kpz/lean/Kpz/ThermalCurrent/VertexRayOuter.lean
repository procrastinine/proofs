import Kpz.ThermalCurrent.VertexRayLever
import Kpz.ThermalCurrent.VertexRayOverlap

/-!
# Multiplicity one on the short-root restriction

On the outer sphere a weight space is a line because one direction
of every root must annihilate it. On the zero-weight Levi highest
space the omitted simple root injects into an outer weight space.
Hence the physical square is multiplicity-free.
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


open Extreme

variable {b c : Matrix (Fin d) Unit ℂ}
    (H : RootFrame U ρ) (hx : U.HighestColumn μ x)

private lemma outer_direction [Nonempty J] (i : J) (hh : μ ⬝ᵥ μ ≤ η ⬝ᵥ η)
    (hw : U.HasWeight X η) (hw' : U.HasWeight Y η)
    (H : RootFrame U ρ) (hx : U.HighestColumn μ x) :
    (U.E i * X = 0 ∧ U.E i * Y = 0) ∨ (U.F i * X = 0 ∧ U.F i * Y = 0) := by
  have hp := square_positive U i
  by_cases h : 0 ≤ η ⬝ᵥ U.rootWeight i
  · have hit {Z : One d} (hz : U.HasWeight Z η) : U.E i * Z = 0 := by
      by_contra he
      have hb := StringWeight.radius H hx (StringWeight.step (U.adjoint_raise i) hz) he
      rw [add_dotProduct,dotProduct_add,dotProduct_add,
        dotProduct_comm (U.rootWeight i) η] at hb
      linarith
    exact Or.inl ⟨hit hw,hit hw'⟩
  have hit {Z : One d} (hz : U.HasWeight Z η) : U.F i * Z = 0 := by
    by_contra he
    have hb := StringWeight.radius H hx (hz.lower i) he
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,
      dotProduct_comm (U.rootWeight i) η] at hb
    linarith
  exact Or.inr ⟨hit hw,hit hw'⟩

private lemma vanish {M : One d} (he : M * (b*bᴴ) = 0) : M*b = 0 := by
  apply Matrix.self_mul_conjTranspose_eq_zero.mp
  rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc M b,he,Matrix.zero_mul]

private lemma column_of_weight [Nonempty J] (H : RootFrame U ρ) (hn : b ≠ 0)
    (hw : U.HasWeight (b*bᴴ) η) {u : L → ℝ} (hu : ∀ i, 0 < U.values u i) :
    Column U V u η b := by
  refine ⟨hn,fun i h => ((hu i).ne' h).elim,fun i => ?_⟩
  rw [SiteRay.self_cartan U H.positive.ne']
  have hz : (U.H i - (η i:ℂ) • 1)*(b*bᴴ) = 0 := by
    rw [sub_mul,hw,smul_mul_assoc,one_mul,sub_self]
  have h := vanish hz
  rwa [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,sub_eq_zero] at h

include H hx

lemma outer [Nonempty J] (hb : b ≠ 0) (hc : c ≠ 0)
    (hw : U.HasWeight (b*bᴴ) η) (hw' : U.HasWeight (c*cᴴ) η)
    (hh : μ ⬝ᵥ μ ≤ η ⬝ᵥ η) : bᴴ*c ≠ 0 := by
  obtain ⟨u,hu⟩ := H.chamber
  refine ((column_of_weight H hb hw hu).pair (column_of_weight H hc hw' hu)
    H.positive.ne' (fun i => ?_)).1
  rw [SiteRay.self_raise U H.positive.ne']
  rcases outer_direction i hh hw hw' H hx with ⟨h,h'⟩|⟨h,h'⟩
  · exact .inl ⟨vanish h,vanish h'⟩
  exact .inr ⟨vanish h,vanish h'⟩

theorem simple (hs : Shortest U μ) (hg : Generates U μ p) (η : L → ℝ) :
    Module.finrank ℂ (U.leviHighest U.H U.E μ η) ≤ 1 := by
  have : Nonempty J := ⟨p⟩
  rcases eq_or_ne (U.leviHighest U.H U.E μ η) ⊥ with hz|hn
  · rw [hz,finrank_bot]; exact Nat.zero_le _
  obtain ⟨z,hz,h₁⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have col {w : Matrix Unit (Fin d) ℂ} (hw : w ∈ U.leviHighest U.H U.E μ η)
      (h₂ : w ≠ 0) : SiteRay.LeviMatrix U μ η (wᵀ * wᵀᴴ) :=
    SiteRay.square_column H.positive.ne' (SiteRay.self_column H.positive.ne' hw h₂)
  have translate (Y : One d) (ξ : L → ℝ)
      (ha : ∀ w ∈ U.leviHighest U.H U.E μ η, w ≠ 0 → Y*wᵀ ≠ 0 ∧
        U.HasWeight ((Y*wᵀ)*(Y*wᵀ)ᴴ) ξ)
      (hh : μ ⬝ᵥ μ ≤ ξ ⬝ᵥ ξ) : Module.finrank ℂ (U.leviHighest U.H U.E μ η) ≤ 1 := by
    refine Branching.small ((Y*zᵀ)ᴴ * Y)ᵀ fun w hw he => ?_
    by_contra h₂
    exact outer H hx (ha z hz h₁).1 (ha w hw h₂).1 (ha z hz h₁).2 (ha w hw h₂).2 hh (by
      simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero,
        Matrix.mul_assoc] using congrArg Matrix.transpose he)
  by_cases hη : η = 0
  · refine translate (U.E p) (U.rootWeight p) ?_ (hs.least p)
    intro w hw hn
    have hz := col hw hn
    have hw' : U.HasWeight (wᵀ * wᵀᴴ) 0 := hη ▸ hz.weight
    have he := zero_injective H hx hs hg hw' hz.ne hz.killed
    have ht := StringWeight.step (U.adjoint_raise p) hw'
    rw [zero_add] at ht
    refine ⟨fun e => he (by rw [← Matrix.mul_assoc,e,Matrix.zero_mul]),fun i => ?_⟩
    rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc _ _ (U.E p)ᴴ,
      Matrix.mul_assoc (U.E p) wᵀ,← mul_assoc,ht,smul_mul_assoc]
  have hc := col hz h₁
  refine translate 1 η ?_ (hs.lower (support H hx hs hc.weight hc.ne) hη)
  intro w hw h₂
  rw [Matrix.one_mul]
  exact ⟨fun h => h₂ (by simpa using congrArg Matrix.transpose h),(col hw h₂).weight⟩

end ShortRoot
end Kpz.ThermalCurrent
