import Kpz.Yangian.RootStrings

/-!
# The third fundamental weight of F₄

Use the twenty-four positive roots in orthonormal coordinates.
Their grades establish the highest-root obstruction and their
heights show that the chosen simple lowering has no further
raising except back to the highest line. The alternating-square
projection then rules out the third fundamental weight.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian.F4

abbrev Weight := Fin 4 → ℝ

def θ : Weight := ![1,1,0,0]
def α : Weight := ![1,0,-1,0]
def β : Weight := ![0,1,1,0]
def δ : Weight := ![1/2,-1/2,-1/2,-1/2]
def ν : Weight := ![1,0,0,0]
def η : Weight := ![1/2,1/2,1/2,1/2]
def direction : Weight := ![1,-1,0,0]
def height : Weight := ![8,3,2,1]

def positive : List Weight :=
  [ν, ![0,1,0,0], ![0,0,1,0], ![0,0,0,1],
    θ, direction, ![1,0,1,0], α, ![1,0,0,1], ![1,0,0,-1],
    β, ![0,1,-1,0], ![0,1,0,1], ![0,1,0,-1], ![0,0,1,1], ![0,0,1,-1],
    η, ![1/2,1/2,1/2,-1/2], ![1/2,1/2,-1/2,1/2], ![1/2,1/2,-1/2,-1/2],
    ![1/2,-1/2,1/2,1/2], ![1/2,-1/2,1/2,-1/2], ![1/2,-1/2,-1/2,1/2], δ]

set_option maxHeartbeats 1000000 in
lemma grades (x : Weight) (hx : x ∈ positive) :
    (x = θ ∨ ∑ k, θ k * x k = 0 ∨ ∑ k, θ k * x k = 1) ∧
    1 ≤ ∑ k, height k * x k := by
  simp only [positive,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    norm_num [Fin.sum_univ_four,θ,α,β,δ,ν,η,direction,height]

variable {N N' d m : ℕ} {G : LieAlg N} {G' : LieAlg N'}
    {V : Rep G (Fin d)} {W : Rep G' (Fin m)} {J : Type*} [Fintype J]
    {R : RootBasis V (Fin 4) J} {A : RootBasis W (Fin 4) J}
    {v : One d} {x : One m}

structure Coordinates (R : RootBasis V (Fin 4) J) : Prop where
  injective : Function.Injective R.rootWeight
  image : ∀ t, (∃ i, R.rootWeight i = t) ↔ t ∈ positive

namespace Coordinates

variable (C : Coordinates R)

include C

theorem grading {t : J} (ht : R.rootWeight t = θ) : R.Grading t (R.values θ) where
  add := R.additive_values _
  two := by
    change (∑ k, θ k * R.rootWeight t k) = 2
    rw [ht]
    norm_num [Fin.sum_univ_four,θ]
  other i hi := by
    have h := grades (R.rootWeight i) ((C.image _).mp ⟨_,rfl⟩)
    exact h.1.resolve_left (fun h' => hi (C.injective (h'.trans ht.symm)))

lemma simple_height (i : J) : 1 ≤ R.values height i :=
  (grades (R.rootWeight i) ((C.image _).mp ⟨_,rfl⟩)).2

lemma transfer (hw : R.w = A.w) : Coordinates A := by
  have he : A.rootWeight = R.rootWeight := by unfold RootBasis.rootWeight; rw [hw]
  exact ⟨he.symm ▸ C.injective,by intro t; rw [he,C.image]⟩

lemma choose_split (hV : 0 < V.cT) (hR : ∀ i, R.E i ≠ 0) :
    ∃ a b t, R.rootWeight a = α ∧ R.rootWeight b = β ∧ R.rootWeight t = θ ∧ R.N a b t ≠ 0 := by
  obtain ⟨a,ha⟩ := (C.image α).mpr (by simp [positive])
  obtain ⟨b,hb⟩ := (C.image β).mpr (by simp [positive])
  obtain ⟨t,ht⟩ := (C.image θ).mpr (by simp [positive])
  refine ⟨a,b,t,ha,hb,ht,RootBasis.add_at hV C.injective (hR a) (hR b) ?_ ?_⟩
  · change (∑ k, R.rootWeight a k * R.rootWeight b k) < 0
    rw [ha,hb]
    norm_num [Fin.sum_univ_four,α,β]
  · rw [ha,hb,ht]
    funext k
    fin_cases k <;> norm_num [θ,α,β]

/-- The alternating highest vector of weight ν + η = ω₃ cannot
give a commuting system. The input intertwiner identifies the module
with the subrepresentation of the tensor square containing that vector. -/
theorem not_commuting (hV : 0 < V.cT) (hR : ∀ i, R.E i ≠ 0)
    (hW : 0 < W.cT) (hA : ∀ i, A.E i ≠ 0) (hw : R.w = A.w)
    (hx : A.HasWeight x ν) (hx0 : x ≠ 0) (he : ∀ i, A.E i * x = 0)
    {l : J} (hl : A.rootWeight l = δ)
    (D : Alternating R v A x (A.F l * x)) (hinj : Function.Injective D.L)
    (hra : ∀ i M, D.L (R.E i * M) = total (A.E i) * D.L M)
    (hct : ∀ a M, D.L (R.H a * M) = total (A.H a) * D.L M) : ¬ R.Commuting := by
  obtain ⟨a,b,t,ha,hb,ht,hab⟩ := C.choose_split hV hR
  have CA := C.transfer hw
  have hsame : A.rootWeight = R.rootWeight := by unfold RootBasis.rootWeight; rw [hw]
  have ha' : A.rootWeight a = α := hsame.symm ▸ ha
  have hb' : A.rootWeight b = β := hsame.symm ▸ hb
  have hδ : A.values height l = 1 := by
    change (∑ k, height k * A.rootWeight l k) = 1
    rw [hl]
    norm_num [Fin.sum_univ_four,height,δ]
  have hy : A.HasWeight (A.F l * x) η := by
    have hh := hx.lower l
    rw [hl,show ν - δ = η by funext k; fin_cases k <;> norm_num [ν,η,δ]] at hh
    exact hh
  have hy0 : A.F l * x ≠ 0 := by
    apply hx.lower_ne_zero hx0 hW (hA l)
    change 0 < ∑ k, A.rootWeight l k * ν k
    rw [hl]
    norm_num [Fin.sum_univ_four,ν,δ]
  have hv := D.highest hinj hra hct hx hy he
    ((hx.highest he).simple_lower hW.ne' (A.additive_values height) CA.simple_height hδ)
  refine D.not_commuting (a := a) (b := b) (u := direction) hx hy ?_ ?_ CA.injective ?_ ?_
    hv (C.grading ht) hV.ne' hw hab ?_ ?_ ?_
  · rw [ha']
    intro hz
    have heq := congrFun hz 0
    norm_num [ν,α,η] at heq
  · rw [hb']
    intro hz
    have heq := congrFun hz 0
    norm_num [ν,β,η] at heq
  · rw [ha']
    norm_num [Fin.sum_univ_four,direction,ν,α,η]
  · rw [hb']
    norm_num [Fin.sum_univ_four,direction,ν,β,η]
  · apply hx.lower_ne_zero hx0 hW (hA a)
    change 0 < ∑ k, A.rootWeight a k * ν k
    rw [ha']
    norm_num [Fin.sum_univ_four,ν,α]
  · apply hy.lower_ne_zero hy0 hW (hA b)
    change 0 < ∑ k, A.rootWeight b k * η k
    rw [hb']
    norm_num [Fin.sum_univ_four,η,β]
  · change (∑ k, direction k * A.rootWeight a k) ≠ ∑ k, direction k * A.rootWeight b k
    rw [ha',hb']
    norm_num [Fin.sum_univ_four,direction,α,β]

end Coordinates

end Kpz.Yangian.F4
