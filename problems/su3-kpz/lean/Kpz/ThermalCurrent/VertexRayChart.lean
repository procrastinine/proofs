import Kpz.ThermalCurrent.VertexRootSite
import Kpz.ThermalCurrent.VertexRayCoordinates

/-!
# Grading the product of two powers

A highest column of the product projects to a nonzero Levi highest
column in the smaller factor. The diagonal restriction bounds its
coordinates in a fixed box. The same coordinates give the rational
labels and the estimates needed for transport.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Reduction Kpz.ThermalVertex Kpz.ThermalRegister

variable {I I₀ L J : Type} [Fintype I] [Fintype I₀] [Fintype L] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {Γ : LongRoots I L} {Γ₀ : LongRoots I₀ L}
    {U : RootBasis V L J} {W : Rep G (Fin n)} {R : RootBasis W L J}

variable {S : Kpz.LaxFamily.Setting N d} {U : RootBasis S.V L J}
    {C σ : ℝ} {y : Fin N → ℝ}

open Kpz.ThermalRegister.Casimir Branching

namespace SameRay

variable {p : ℕ}


variable [Nonempty I] [Nonempty J] [NeZero n] [NeZero d]
    {U : RootBasis V L J} {F : Type} [Fintype F] {P : PairSpectrum W V F}
    {root : F} {wt : F → L → ℝ}

theorem rectangle (h : SiteBase U ω ρ ((p:ℝ) • ω) Γ Γ₀)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (q : Cover U.rootWeight ω Γ false) (g : AuxInput U R s ω Γ Γ₀)
    (hs : 1 ≤ s) (hp : p ≤ s)
    (D : P.HighestSectors R U.H U.E wt) (ht : wt root = (s:ℝ) • ω + (p:ℝ) • ω) :
    (∃ C : Cominuscule P s p I L, ∀ i, C.m root i = 0) ∧
      Nonempty (SiteLevels P root s (width I p) (radius Γ ω ρ p)) := by
  classical
  obtain ⟨X,hX⟩ := g.highest
  obtain ⟨Y,hY⟩ := h.highest
  obtain ⟨hd,hl⟩ := Branching.ordinary q h.frame hc hY
  have ha := h.auxiliary g hs
  have hw : ∀ η, 0 < Module.finrank ℂ (R.leviHighest U.H U.E ((s:ℝ) • ω) η) →
      ∃ x : Box I p, η = weight Γ ω x := by
    intro η hη
    rw [PowerPair.levi_same (h.same g hs) hs] at hη
    obtain ⟨x,hb,he⟩ := hl η hη
    exact ⟨fun i => ⟨x i,Nat.lt_succ_of_le (hb i)⟩,he⟩
  obtain ⟨e,he⟩ := PowerPair.embedding ha hX D hw (fun η => by
    rw [PowerPair.levi_same (h.same g hs) hs]; exact hd η)
  obtain ⟨u,hu⟩ := ha.chamber
  let C : Cominuscule P s p I L :=
    { roots := Γ
      m := fun j i => (e j i).val
      highest := wt
      top := ((s:ℝ) + p) • ω
      ρ := ρ
      offset := (N:ℝ)*W.cT + N*V.cT
      bounded := fun j i => by rw [min_eq_right hp]; exact Nat.le_of_lt_succ (e j i).isLt
      pairing := fun i => by rw [smul_dotProduct,h.pairing,smul_eq_mul,mul_one]
      dominant := h.positive
      coordinates := fun j => by rw [he,weight,add_smul]; abel
      distinct := PowerPair.distinct ha hX D (fun η => by
        rw [PowerPair.levi_same (h.same g hs) hs]; exact hd η)
      casimir := PowerPair.eigen ha D
      selection := fun _ _ h' => D.length_bound ha.positive.ne' hu ha.short h' }
  have ht₀ : level (e root) = 0 := by
    have hh := direction h.pairing (e root)
    have hz := add_left_cancel ((he root).symm.trans ht)
    rw [hz,sub_self,dotProduct_zero] at hh
    exact_mod_cast hh.symm
  refine ⟨⟨C,fun i => ?_⟩,⟨fun j => level (e j),ht₀,?_,card e,fun j => level_bound (e j),?_⟩⟩
  · exact Nat.eq_zero_of_le_zero ((single_le_sum (f:=fun k => (e root k).val)
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans ht₀.le)
  · intro i j hed
    obtain ⟨k,hk | hk⟩ := C.matches_spectrum.step hed
    · exact Or.inl (step (i:=k) (x:=e i) (y:=e j) hk)
    exact Or.inr (step (i:=k) (x:=e j) (y:=e i) hk)
  intro j
  rw [PowerPair.eigen ha D,PowerPair.eigen ha D,he j,ht]
  exact deviation h.pairing ρ s p (e j) _

theorem chart (h : SiteBase U ω ρ ((p:ℝ) • ω) Γ Γ₀)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (q : Cover U.rootWeight ω Γ false) (g : AuxInput U R s ω Γ Γ₀)
    (hs : 1 ≤ s) (hp : p ≤ s) :
    ∃ (F : Type) (_ : Fintype F) (P : PairSpectrum W V F) (root : F) (z : ℝ → F → ℂ),
      P.Labels root z ∧ Nonempty (SiteLevels P root s (width I p) (radius Γ ω ρ p)) := by
  obtain ⟨X,hX⟩ := g.highest
  obtain ⟨Y,hY⟩ := h.highest
  obtain ⟨F,inst,P,root,wt,D,ht⟩ := g.matching.physical (h.auxiliary g hs) hX hY
  obtain ⟨⟨C,_⟩,hw⟩ := rectangle h hc q g hs hp D ht
  exact ⟨F,inst,P,root,_,C.phases root,hw⟩

end SameRay
end Kpz.ThermalCurrent
