import Kpz.ThermalCurrent.VertexQuadraticRoots

/-!
# Three possible components without a tensor-product formula

The raising equations on the physical spin exclude the zero weight
and leave at most one line at every other allowed weight. The same
three lines therefore bound the multiplicities at all widths.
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

namespace Chain

variable (C : Chain U ρ θ ν τ h) (hx : U.HighestColumn ν x)

def additions (θ ν τ : L → ℝ) : Fin 3 → L → ℝ := ![ν,τ,ν-θ]

def mode (s : ℕ) (h : ℝ) : Fin 3 → ℝ := ![(s:ℝ)+h/2,h/6,1-(s:ℝ)-h/2]

include C in
lemma auxCas (s : ℕ) : rootCasimir ρ ((s:ℝ) • θ) = 2*s*(s+h-1) := by
  have he := C.cas
  rw [rootCasimir,C.norm] at he
  rw [rootCasimir,smul_dotProduct,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,C.norm]
  linear_combination (s:ℝ) * he

include C in
lemma delta (s : ℕ) (k : Fin 3) :
    (rootCasimir ρ ((s:ℝ) • θ + additions θ ν τ k) -
      (rootCasimir ρ ((s:ℝ) • θ) + rootCasimir ρ ν))/2 + h/2 = mode s h k := by
  have hc := C.correction
  have ht := C.cas
  rw [rootCasimir,rootCasimir] at hc
  rw [rootCasimir,C.norm] at ht
  fin_cases k <;> simp [additions,mode,rootCasimir,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,dotProduct_sub,sub_dotProduct,C.norm,C.left,C.middle,
    dotProduct_comm ν θ,dotProduct_comm τ θ] <;> linarith

include C hx

lemma lower (hZ : SiteRay.LeviMatrix U θ η X) : ν ⬝ᵥ ν ≤ η ⬝ᵥ η := by
  obtain ⟨j,hj⟩ := C.highest
  have : Nonempty J := ⟨j⟩
  apply C.site.lower (support C.frame hx C.site hZ.weight hZ.ne)
  intro he
  subst η
  apply no_zero C.frame hx C.site hZ.weight hZ.ne
  intro i
  rcases C.generates i with hi|hi
  · exact Or.inl (hZ.killed i hi)
  exact Or.inr hi

lemma levi_labels (η : L → ℝ) (hg : 0 < Module.finrank ℂ (U.leviHighest U.H U.E θ η)) :
    ∃ k, η = additions θ ν τ k := by
  obtain ⟨j,hj⟩ := C.highest
  have : Nonempty J := ⟨j⟩
  obtain ⟨z,hz,h₁⟩ := Branching.nonzero hg
  have hv := SiteRay.square_column C.frame.positive.ne'
    (SiteRay.self_column C.frame.positive.ne' hz h₁)
  have hr := support C.frame hx C.site hv.weight hv.ne
  have hn : η ≠ 0 := by
    intro he
    have h₀ := C.lower hx hv
    rw [he,zero_dotProduct] at h₀
    obtain ⟨k,hk⟩ := C.site.root
    rw [← hk] at h₀
    exact (square_positive U k).not_ge h₀
  have hd (k : J) (he : θ ⬝ᵥ U.rootWeight k = 0) : 0 ≤ U.rootWeight k ⬝ᵥ η :=
    (StringWeight.dominant C.frame hv.weight hv.ne (hv.killed k he)).1
  rcases C.survives η hr hn (StringWeight.radius C.frame hx hv.weight hv.ne) hd
    with he|he|he
  · exact ⟨0,he⟩
  · exact ⟨1,he⟩
  exact ⟨2,he⟩

lemma simple (η : L → ℝ) : Module.finrank ℂ (U.leviHighest U.H U.E θ η) ≤ 1 := by
  obtain ⟨j,hj⟩ := C.highest
  have : Nonempty J := ⟨j⟩
  rcases eq_or_ne (U.leviHighest U.H U.E θ η) ⊥ with hz|hn
  · rw [hz,finrank_bot]; exact Nat.zero_le _
  obtain ⟨z,hz,h₁⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine Branching.small (zᵀᴴ)ᵀ fun w hw he => ?_
  by_contra h₂
  have hu := C.frame.positive.ne'
  have hb := SiteRay.self_column hu hz h₁
  have hc := SiteRay.self_column hu hw h₂
  have hm := SiteRay.square_column hu hb
  exact outer C.frame hx hb.ne hc.ne hm.weight (SiteRay.square_column hu hc).weight
    (C.lower hx hm) (by simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,
      Matrix.transpose_zero] using congrArg Matrix.transpose he)

open Reduction

theorem modes [NeZero d] [NeZero n] (hs : 1 ≤ s)
    (ha : Matching R V U.H U.E) {y : Matrix (Fin n) Unit ℂ}
    (hy : R.HighestColumn ((s:ℝ) • θ) y) :
    ∃ (F : Type) (_ : Fintype F) (P : PairSpectrum W V F), P.Irreducible ∧
      ∃ f : F ↪ Fin 3, ∀ i, P.x i + h/2 = mode s h (f i) := by
  obtain ⟨j,hj⟩ := C.highest
  have : Nonempty J := ⟨j⟩
  have hn : θ ≠ 0 := fun hz => by simpa [hz] using C.norm
  have hu := ha.frame C.frame (Reduction.nontrivial hy (smul_ne_zero (by positivity) hn))
  have hw := ha.same C.frame.positive.ne' hu.faithful
  obtain ⟨F,inst,P,wt,D⟩ := ha.product hu
  obtain ⟨f,hf⟩ := PowerPair.embedding (μ:=additions θ ν τ) hu hy D
    (fun η => by rw [PowerPair.levi_same hw hs]; exact C.levi_labels hx η)
    (fun η => by rw [PowerPair.levi_same hw hs]; exact C.simple hx η)
  refine ⟨F,inst,P,D.irreducible,f,fun i => ?_⟩
  rw [PowerPair.eigen hu D i,hf,hu.casimir hy,C.frame.casimir hx,C.delta]

end Chain
end ShortRoot
end Kpz.ThermalCurrent
