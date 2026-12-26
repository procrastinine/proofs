import Kpz.YangianCorrected.ExchangeWords
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The highest weight of an irreducible module

In a finite-dimensional irreducible module for the exchange relation, the
eigenspace of the highest weight is one-dimensional. On this subspace the
diagonal coefficients commute. A common eigenvector generates an invariant
subspace whose other vectors all have a smaller weight.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Module Module.End Finset
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ → Block (Module.End ℂ V)}

/-- The coefficients have no invariant subspace. -/
def Simple (M : ℕ → Block (Module.End ℂ V)) : Prop :=
  ∀ W : Submodule ℂ V, (∀ n i j, ∀ x ∈ W, M n i j x ∈ W) → W = ⊥ ∨ W = ⊤

/-- The off-diagonal coefficients change the weight by two. -/
structure Weighted (H : Module.End ℂ V) (M : ℕ → Block (Module.End ℂ V)) : Prop where
  lower : ∀ n x, H (M n 0 1 x) = M n 0 1 (H x) - (2:ℂ) • M n 0 1 x
  raise : ∀ n x, H (M n 1 0 x) = M n 1 0 (H x) + (2:ℂ) • M n 1 0 x
  first : ∀ n x, H (M n 0 0 x) = M n 0 0 (H x)
  last : ∀ n x, H (M n 1 1 x) = M n 1 1 (H x)

namespace EntryExchange
variable (hM : EntryExchange M)
include hM

theorem commute_first (m n : ℕ) (x : V) : M m 0 0 (M n 0 0 x) = M n 0 0 (M m 0 0 x) := by
  induction h : m+n using Nat.strong_induction_on generalizing m n with
  | _ k ih =>
    rw [hM.commute_apply m n 0 0 0 0 x,Finset.sum_eq_zero,smul_zero,sub_zero]
    intro p hp
    rw [mem_range] at hp
    rw [ih (p+(m+n-1-p)) (by omega) _ _ rfl,sub_self]

theorem commute_last (m n : ℕ) (x : V) : M m 1 1 (M n 1 1 x) = M n 1 1 (M m 1 1 x) := by
  induction h : m+n using Nat.strong_induction_on generalizing m n with
  | _ k ih =>
    rw [hM.commute_apply m n 1 1 1 1 x,Finset.sum_eq_zero,smul_zero,sub_zero]
    intro p hp
    rw [mem_range] at hp
    rw [ih (p+(m+n-1-p)) (by omega) _ _ rfl,sub_self]

variable {U : Submodule ℂ V}

theorem commute_mixed (hU : Highest M U) (m n : ℕ) {x : V} (hx : x ∈ U) :
    M m 0 0 (M n 1 1 x) = M n 1 1 (M m 0 0 x) := by
  rw [hM.commute_apply m n 1 1 0 0 x,Finset.sum_eq_zero,smul_zero,sub_zero]
  intro p _
  rw [hU.raise _ x hx,hU.raise _ x hx,map_zero,map_zero,sub_zero]

end EntryExchange

namespace Weighted
variable {H : Module.End ℂ V} (hH : Weighted H M) {w : ℂ}
include hH

theorem highest (hw : ¬ HasEigenvalue H (w+2)) : Highest M (eigenspace H w) where
  raise n x hx := by
    rw [mem_eigenspace_iff] at hx
    by_contra h
    refine hw (hasEigenvalue_of_hasEigenvector (x:=M n 1 0 x) ⟨?_,h⟩)
    rw [mem_eigenspace_iff,hH.raise,hx,map_smul,add_smul]
  first n x hx := by
    rw [mem_eigenspace_iff] at hx ⊢
    rw [hH.first,hx,map_smul]
  last n x hx := by
    rw [mem_eigenspace_iff] at hx ⊢
    rw [hH.last,hx,map_smul]

theorem layer_weight {U : Submodule ℂ V} (hU : U ≤ eigenspace H w) (k : ℕ) :
    layer M U k ≤ eigenspace H (w-2*k) := by
  induction k with
  | zero => simpa [layer] using hU
  | succ k ih =>
    refine iSup_le fun n => ?_
    rintro _ ⟨x,hx,rfl⟩
    have h := mem_eigenspace_iff.mp (ih hx)
    rw [mem_eigenspace_iff,hH.lower,h,map_smul,← sub_smul]
    congr 1
    push_cast
    ring

/-- The part of highest weight in the span of the lowered vectors is the initial subspace. -/
theorem lowerings_top {U : Submodule ℂ V} (hU : U ≤ eigenspace H w) :
    lowerings M U ⊓ eigenspace H w ≤ U := by
  rintro x ⟨hx,hw⟩
  have hs : lowerings M U ≤ U ⊔ ⨆ (μ : ℂ) (_ : μ ≠ w), eigenspace H μ := by
    refine iSup_le fun k => ?_
    rcases k with _ | k
    · exact le_sup_left
    · refine (hH.layer_weight hU (k+1)).trans (le_trans ?_ le_sup_right)
      refine le_iSup₂ (f:=fun (μ : ℂ) (_ : μ ≠ w) => eigenspace H μ) (w-2*(k+1:ℕ)) ?_
      intro h
      have : (2:ℂ)*((k+1:ℕ):ℂ) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp this with h | h
      · norm_num at h
      · exact absurd (Nat.cast_eq_zero.mp h) (by omega)
  obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp (hs hx)
  have hz' : z ∈ eigenspace H w := by
    have := Submodule.sub_mem _ hw (hU hu)
    rwa [add_sub_cancel_left] at this
  have h₀ : z = 0 := by
    have hd := (eigenspaces_iSupIndep H) w
    rw [disjoint_iff] at hd
    have : z ∈ eigenspace H w ⊓ ⨆ (μ : ℂ) (_ : μ ≠ w), eigenspace H μ := ⟨hz',hz⟩
    rw [hd] at this
    exact (Submodule.mem_bot ℂ).mp this
  rw [h₀,add_zero]
  exact hu

variable (hM : EntryExchange M) (hs : Simple M)
include hM hs

theorem highest_unique {U : Submodule ℂ V} (hU : U ≤ eigenspace H w) (h : Highest M U)
    (h₀ : U ≠ ⊥) : U = eigenspace H w := by
  refine le_antisymm hU fun x hx => ?_
  have ht : lowerings M U = ⊤ := (hs _ (hM.lowerings_stable h)).resolve_left fun hb =>
    h₀ (le_bot_iff.mp (hb ▸ layer_lowerings (M:=M) U 0))
  exact hH.lowerings_top hU ⟨ht ▸ Submodule.mem_top,hx⟩

variable [FiniteDimensional ℂ V] (hw : ¬ HasEigenvalue H (w+2))
include hw

/-- An operator that commutes with the diagonal coefficients on the highest weight is a number. -/
theorem highest_scalar {T : Module.End ℂ V} (ht : ∀ x ∈ eigenspace H w, T x ∈ eigenspace H w)
    (hf : ∀ n, ∀ x ∈ eigenspace H w, T (M n 0 0 x) = M n 0 0 (T x))
    (hl : ∀ n, ∀ x ∈ eigenspace H w, T (M n 1 1 x) = M n 1 1 (T x)) :
    ∃ a : ℂ, ∀ x ∈ eigenspace H w, T x = a • x := by
  by_cases h₀ : eigenspace H w = ⊥
  · exact ⟨0,fun x hx => by rw [h₀,Submodule.mem_bot] at hx; simp [hx]⟩
  have : Nontrivial (eigenspace H w) := Submodule.nontrivial_iff_ne_bot.mpr h₀
  obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue (T.restrict ht)
  obtain ⟨y,hy,hy₀⟩ := ha.exists_hasEigenvector
  have hh := hH.highest hw
  refine ⟨a,fun x hx => ?_⟩
  have he : eigenspace H w ⊓ eigenspace T a = eigenspace H w := by
    refine hH.highest_unique hM hs inf_le_left ⟨fun n x hx => hh.raise n x hx.1,fun n x hx => ?_,
      fun n x hx => ?_⟩ ?_
    · refine ⟨hh.first n x hx.1,?_⟩
      have := mem_eigenspace_iff.mp hx.2
      exact mem_eigenspace_iff.mpr (by rw [hf n x hx.1,this,map_smul])
    · refine ⟨hh.last n x hx.1,?_⟩
      have := mem_eigenspace_iff.mp hx.2
      exact mem_eigenspace_iff.mpr (by rw [hl n x hx.1,this,map_smul])
    · refine (Submodule.ne_bot_iff _).mpr ⟨y,⟨y.2,?_⟩,fun h => hy₀ (Subtype.ext h)⟩
      have := congrArg Subtype.val (mem_eigenspace_iff.mp hy)
      exact mem_eigenspace_iff.mpr this
  rw [← he] at hx
  exact mem_eigenspace_iff.mp hx.2

/-- The highest weight has multiplicity one, and the diagonal coefficients act on it by numbers. -/
theorem highest_line {x : V} (hx : x ∈ eigenspace H w) (h₀ : x ≠ 0) :
    eigenspace H w = Submodule.span ℂ {x} ∧
      ∃ a d : ℕ → ℂ, ∀ n, M n 0 0 x = a n • x ∧ M n 1 1 x = d n • x := by
  have hh := hH.highest hw
  have ha (n : ℕ) := hH.highest_scalar hM hs hw (T:=M n 0 0) (hh.first n)
    (fun m y _ => hM.commute_first n m y) (fun m y hy => hM.commute_mixed hh n m hy)
  have hd (n : ℕ) := hH.highest_scalar hM hs hw (T:=M n 1 1) (hh.last n)
    (fun m y hy => (hM.commute_mixed hh m n hy).symm) (fun m y _ => hM.commute_last n m y)
  choose a ha using ha
  choose d hd using hd
  refine ⟨?_,a,d,fun n => ⟨ha n x hx,hd n x hx⟩⟩
  have hl : Submodule.span ℂ {x} ≤ eigenspace H w := by
    rwa [Submodule.span_le,Set.singleton_subset_iff]
  refine (hH.highest_unique hM hs hl ⟨fun n y hy => hh.raise n y (hl hy),fun n y hy => ?_,
    fun n y hy => ?_⟩ (by simpa using h₀)).symm
  · rw [ha n y (hl hy)]
    exact Submodule.smul_mem _ _ hy
  · rw [hd n y (hl hy)]
    exact Submodule.smul_mem _ _ hy

end Weighted

/-- A finite-dimensional module has a highest weight. -/
theorem exists_highest [FiniteDimensional ℂ V] [Nontrivial V] (H : Module.End ℂ V) :
    ∃ w, HasEigenvalue H w ∧ ∀ z, HasEigenvalue H z → z.re ≤ w.re := by
  obtain ⟨w,hw⟩ := Module.End.exists_eigenvalue H
  have hf : Set.Finite {z | HasEigenvalue H z} := Module.End.finite_hasEigenvalue H
  obtain ⟨w,hw,h⟩ := hf.toFinset.exists_max_image Complex.re ⟨w,by simpa using hw⟩
  exact ⟨w,by simpa using hw,fun z hz => h z (by simpa using hz)⟩

end Fundamental
end Kpz.Yangian.Corrected
