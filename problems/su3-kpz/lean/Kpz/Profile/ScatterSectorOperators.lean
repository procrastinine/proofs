import Kpz.Profile.ScatterHighestSector

/-!
# The projection onto each highest-weight sector

To test an operator commuting with the action, it suffices to test it
on highest vectors. Its range is stable, so a nonzero range contains
a highest vector. For a general operator we use the orthogonal
complement of its kernel in place of its range.
-/

noncomputable section

open Matrix Kpz.Lax Finset
open scoped ComplexOrder

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {X Y : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)}
  {μ ν : Fin d → ℂ} {x y : ι → ℂ}

namespace Sectors

def P (X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)) (μ : Fin d → ℂ) :=
  Columns.project (space X μ)

lemma comm (hb : Brackets X X) (hh : Xᴴ = X) (μ : Fin d → ℂ) (i j : Fin d) :
    Commute (P X μ) (X i j) := by
  apply Columns.comm _ (stable hb μ i j)
  have hj : (X i j)ᴴ = X j i := congrArg (fun M => M j i) hh
  rw [hj]
  exact stable hb μ j i

lemma fixes (hx : Extremal X x μ) : P X μ *ᵥ x = x :=
  (Columns.fixes _ _).mpr (highest hx)

lemma kills (hh : Xᴴ = X) (hx : Extremal X x μ) (hne : μ ≠ ν) : P X ν *ᵥ x = 0 := by
  apply Columns.zero
  intro y hy
  let K := LinearMap.ker (vectorTest x)
  have hl : Lower K X := fun _ _ hij v _ => hx.lower_bra hh hij v
  exact hy K hl (fun _ hz => orthogonal hh hx hz hne)

lemma orth (hh : Xᴴ = X) (hb : Brackets X X) (hne : μ ≠ ν) :
    P X μ * P X ν = 0 := by
  let K := LinearMap.ker (P X μ).mulVecLin
  have hl : Lower K X := by
    intro i j _ v hv
    change P X μ *ᵥ v = 0 at hv
    change P X μ *ᵥ X i j *ᵥ v = 0
    rw [mulVec_mulVec,(comm hb hh μ i j).eq,← mulVec_mulVec,hv,mulVec_zero]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec,zero_mulVec]
  have hn := Columns.mem (space X ν) (Pi.single i 1)
  exact hn K hl (fun _ hx => kills hh hx hne.symm)

lemma highest_in (hh : Xᴴ = X) (hx : Extremal X x μ) (hn : x ≠ 0)
    (he : P X ν *ᵥ x = x) : μ = ν := by
  by_contra h
  exact hn (he.symm.trans (kills hh hx h))

lemma stable_full (hb : Brackets X X) (hh : Xᴴ = X) {W : Submodule ℂ (ι → ℂ)}
    (hs : Stable W X) (h : ∀ x, x ≠ 0 → ∀ μ, Extremal X x μ → x ∈ W) :
    ∀ v, v ∈ W := by
  let A := Columns.project W
  let K := LinearMap.ker A.mulVecLin
  have hk : Stable K X := by
    intro i j v hv
    have hs' : (X i j)ᴴ = X j i := congrArg (fun M => M j i) hh
    have hc : Commute A (X i j) := Columns.comm W (hs i j) (by rw [hs'];exact hs j i)
    change A *ᵥ v = 0 at hv
    change A *ᵥ X i j *ᵥ v = 0
    rw [mulVec_mulVec,hc.eq,← mulVec_mulVec,hv,mulVec_zero]
  have hK : K = ⊥ := by
    by_contra hn
    obtain ⟨x,hx,h₀,μ,hm⟩ := highest_exists hb hk hn
    exact h₀ (((Columns.fixes W x).mpr (h x h₀ μ hm)).symm.trans hx)
  intro v
  have hv : v - A *ᵥ v ∈ K := by
    change A *ᵥ (v - A *ᵥ v) = 0
    rw [mulVec_sub,mulVec_mulVec,show A * A = A from Columns.idem _,sub_self]
  rw [hK,Submodule.mem_bot,sub_eq_zero] at hv
  exact (Columns.fixes W _).mp hv.symm

lemma test (hb : Brackets X X) (hh : Xᴴ = X) {A : Matrix ι ι ℂ}
    (hc : ∀ i j, Commute A (X i j))
    (h : ∀ x, x ≠ 0 → ∀ μ, Extremal X x μ → A *ᵥ x = 0) :
    A = 0 := by
  have hs : Stable (LinearMap.ker A.mulVecLin) X := by
    intro i j v hv
    change A *ᵥ v = 0 at hv
    change A *ᵥ X i j *ᵥ v = 0
    rw [mulVec_mulVec,(hc i j).eq,← mulVec_mulVec,hv,mulVec_zero]
  exact Matrix.ext_of_mulVec_single fun i => by
    rw [zero_mulVec]
    exact stable_full hb hh hs h _

end Sectors
end Kpz.Profile.Scatter
