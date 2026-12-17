import Kpz.ThermalCurrent.VertexPowerProduct
import Kpz.ThermalCurrent.VertexPowerSector

/-!
# The Levi restrictions needed for three tensor products

Restricting along a ray gives the same Levi algebra for every
positive multiple. For a product of two powers we restrict using
the larger power, which places the coordinate bound on the smaller
one. Transposition of a highest matrix interchanges the factors.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace PowerPair

variable {I J : Type} [Fintype I] [Fintype J] {K : ℕ}
    {R : RootBasis V I J} {x : Matrix (Fin d) Unit ℂ} {ν : I → ℝ}

open PairSpectrum

variable {B : Rep G α} {F : Type} [Fintype F] {wt : F → I → ℝ}
    {P : PairSpectrum V B F} {H : I → Mat α} {E : J → Mat α} {ρ : I → ℝ}

open Kpz.ThermalRegister

variable {W : Rep G (Fin n)} {U : RootBasis W I J} {ω : I → ℝ}
    {s t : ℕ} {T : Type} [Fintype T] {Γ : LongRoots T I}

omit [DecidableEq α] in
lemma levi_same (hr : R.rootWeight = U.rootWeight) (hs : 1 ≤ s)
    (H : I → Mat α) (E : J → Mat α) (η : I → ℝ) :
    R.leviHighest H E ((s:ℝ) • ω) η = U.leviHighest H E ω η := by
  have he (i : J) : R.values ((s:ℝ) • ω) i = 0 ↔ U.values ω i = 0 := by
    change (s:ℝ) • ω ⬝ᵥ R.rootWeight i = 0 ↔ ω ⬝ᵥ U.rootWeight i = 0
    rw [hr,smul_dotProduct,smul_eq_mul,mul_eq_zero]
    exact or_iff_right (by positivity)
  ext X
  change ((∀ i, R.values ((s:ℝ) • ω) i = 0 → X * (E i)ᵀ = 0) ∧ _) ↔
    ((∀ i, U.values ω i = 0 → X * (E i)ᵀ = 0) ∧ _)
  simp only [he]

private def transpose_highest (R : RootBasis V I J) (U : RootBasis W I J) (μ : I → ℝ) :
    R.tensorHighest U.H U.E μ →ₗ[ℂ] U.tensorHighest R.H R.E μ where
  toFun X := ⟨X.valᵀ,by
    constructor
    · intro i
      simpa only [transpose_add,transpose_mul,transpose_transpose,transpose_zero,
        add_comm] using congrArg Matrix.transpose (X.property.1 i)
    intro a
    simpa only [transpose_add,transpose_mul,transpose_transpose,transpose_smul,
      add_comm] using congrArg Matrix.transpose (X.property.2 a)⟩
  map_add' X Y := Subtype.ext (transpose_add _ _)
  map_smul' z X := Subtype.ext (transpose_smul _ _)

theorem levi_reverse {P : PairSpectrum V W F}
    {y : Matrix (Fin n) Unit ℂ} (hW : W.cT ≠ 0)
    (hy : U.HighestColumn ν y) (D : P.HighestSectors R U.H U.E wt) (μ : I → ℝ) :
    Nat.card {j // wt j = μ} ≤ Module.finrank ℂ (U.leviHighest R.H R.E ν (μ-ν)) := by
  have hi : Function.Injective (transpose_highest R U μ) := by
    intro X Y he
    exact Subtype.ext (Matrix.transpose_injective (congrArg Subtype.val he))
  exact (D.multiplicity μ).trans
    ((LinearMap.finrank_le_finrank_of_injective hi).trans (hy.levi_bound hW _ _ _))


variable [NeZero d] [Nonempty J]

def dualSpectrum (V : Rep G (Fin d)) (Sec : LaxData.Sectors V.T) :=
  endSpectrum Sec (PowerDual.eigenvalues V Sec) (PowerDual.eigenvalues_spec V Sec)

private lemma joint_zero (Sec : LaxData.Sectors V.T) (M : One d) :
    joint M (-Mᵀ) * (dualSpectrum V Sec).P 0 = 0 := by
  apply flatten_ext
  intro X
  rw [← Matrix.mulVec_mulVec,Matrix.zero_mulVec]
  change (joint M (-Mᵀ)) *ᵥ (asPair (Sec.P 0) *ᵥ flatten X) = 0
  rw [asPair_apply,Sec.P_zero_apply,joint,Matrix.add_mulVec,flatten_kron,flatten_kron,
    Matrix.transpose_neg,Matrix.transpose_one,Matrix.transpose_transpose]
  simp only [one_mul,mul_one,smul_neg,mul_smul_comm,smul_mul_assoc,
    map_neg,add_neg_cancel]

omit [Nonempty J] in
lemma dual_origin {Sec : LaxData.Sectors V.T} {wt : Fin (Sec.k+1) → I → ℝ}
    (D : (dualSpectrum V Sec).HighestSectors R
      (fun a => -(R.H a)ᵀ) (fun i => -(R.E i)ᵀ) wt) : wt 0 = 0 := by
  let P := dualSpectrum V Sec
  ext a
  have he := D.weight 0 _ (P.idem 0) (fun i => joint_zero Sec (R.E i)) a
  rw [joint_zero] at he
  exact Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp he.symm).resolve_right (P.nonzero 0))

def DualLevi (R : RootBasis V I J) (ω η : I → ℝ) :=
  R.leviHighest (fun a => -(R.H a)ᵀ) (fun i => -(R.E i)ᵀ) ω η

theorem dual_of_levi {Sec : LaxData.Sectors V.T} {wt : Fin (Sec.k+1) → I → ℝ}
    (h : RootFrame R ρ) (hs : 1 ≤ s) (hx : R.HighestColumn ((s:ℝ) • ω) x)
    (D : (dualSpectrum V Sec).HighestSectors R
      (fun a => -(R.H a)ᵀ) (fun i => -(R.E i)ᵀ) wt)
    (hm : ∀ η, Module.finrank ℂ (DualLevi R ω η) ≤ 1)
    (hl : ∀ η, 0 < Module.finrank ℂ (DualLevi R ω η) →
      ∃ y : T → ℕ, (∀ i, y i ≤ s) ∧ η = Γ.lower (fun i => y i) - (s:ℝ) • ω) :
    Nonempty (PowerDual (A:=V) Sec s Γ ρ) := by
  apply dual h D _ _ (dual_origin D)
  · apply distinct h hx D
    intro η
    rw [levi_same (U:=R) rfl hs]
    exact hm η
  intro j
  have he := levi h hx D j
  rw [levi_same (U:=R) rfl hs] at he
  obtain ⟨y,hy,hη⟩ := hl _ he
  exact ⟨y,hy,sub_left_inj.mp hη⟩


theorem exchange_of_levi [NeZero n] {P : PairSpectrum V W F} {y : Matrix (Fin n) Unit ℂ}
    (h : RootFrame R ρ) (h' : RootFrame U ρ) (hr : R.rootWeight = U.rootWeight)
    (hs : 1 ≤ s) (ht : s ≤ t)
    (hx : R.HighestColumn ((s:ℝ) • ω) x) (hy : U.HighestColumn ((t:ℝ) • ω) y)
    (D : P.HighestSectors R U.H U.E wt)
    (hp : ∀ i, ω ⬝ᵥ Γ.γ i = 1) (hq : ∀ i, 0 ≤ ρ ⬝ᵥ Γ.γ i)
    (hm : ∀ η, Module.finrank ℂ (U.leviHighest U.H U.E ω η) ≤ 1)
    (hl : ∀ η, 0 < Module.finrank ℂ (R.leviHighest R.H R.E ω η) →
      ∃ y : T → ℕ, (∀ i, y i ≤ s) ∧ η = (s:ℝ) • ω - Γ.lower (fun i => y i)) :
    Nonempty (Cominuscule P s t T I) := by
  apply exchange h D hp hq
  · apply distinct h hx D
    intro η
    rw [levi_same hr hs]
    exact hm η
  intro j
  have : Nonempty {k // wt k = wt j} := ⟨⟨j,rfl⟩⟩
  have he := lt_of_lt_of_le Nat.card_pos (levi_reverse h'.positive.ne' hy D (wt j))
  rw [levi_same hr.symm (hs.trans ht)] at he
  obtain ⟨z,hz,hη⟩ := hl _ he
  refine ⟨z,by rw [min_eq_left ht]; exact hz,?_⟩
  rw [add_smul,← sub_add_cancel (wt j) ((t:ℝ) • ω),hη]
  abel

theorem site_of_levi [NeZero n] {P : PairSpectrum V W F}
    {m : ℕ} {μ : Fin (m+1) → I → ℝ} {root : F}
    (h : RootFrame R ρ) (hs : 1 ≤ s) (hr : R.rootWeight = U.rootWeight)
    (hx : R.HighestColumn ((s:ℝ) • ω) x) (D : P.HighestSectors R U.H U.E wt)
    (hl : ∀ η, 0 < Module.finrank ℂ (U.leviHighest U.H U.E ω η) → ∃ i, η = μ i)
    (hm : ∀ η, Module.finrank ℂ (U.leviHighest U.H U.E ω η) ≤ 1)
    (ht : wt root = (s:ℝ) • ω + μ 0)
    (hg : ∀ i, ω ⬝ᵥ (μ 0 - μ i) = (i.val : ℝ))
    (hw : ∀ k, |ω ⬝ᵥ U.rootWeight k| ≤ 1) :
    Nonempty (PowerSite P root s ω ρ μ) := by
  apply site h hx D _ _ ht hg
  · rw [hr]; exact hw
  · intro η
    rw [levi_same hr hs]
    exact hl η
  · intro η
    rw [levi_same hr hs]
    exact hm η

end PowerPair
end Kpz.ThermalCurrent
