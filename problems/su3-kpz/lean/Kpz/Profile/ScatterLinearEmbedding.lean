import Kpz.Profile.ScatterOrbitHighest
import Kpz.Profile.ScatterHighestLine

/-!
# Embedding a cyclic highest-weight representation

Equality of the highest weights gives equality of all word moments.
It is enough for the source vector to be cyclic. The target may be
a proper invariant subspace in a reducible representation.
-/

noncomputable section
open Matrix

namespace Kpz.Profile.Scatter

variable {ι κ d : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype d] [LinearOrder d]

namespace Pencil

variable {P : Pencil d (Matrix ι ι ℂ)} {Q : Pencil d (Matrix κ κ ℂ)}
  {x : ι → ℂ} {y : κ → ℂ}

lemma common_of_cyclic (h : Cyclic P.S x) (Q : Pencil d (Matrix κ κ ℂ)) (y : κ → ℂ) :
    ∀ v, ∃ w, (v,w) ∈ P.commonOrbit Q x y := by
  let K := P.commonOrbit Q x y
  let W : Submodule ℂ (ι → ℂ) := K.map (LinearMap.fst ℂ (ι → ℂ) (κ → ℂ))
  have hx : x ∈ W := ⟨(x,y),common_seed _ _ _ _,rfl⟩
  have hs : Stable W P.S := by
    rintro i j _ ⟨p,hp,rfl⟩
    exact ⟨_,common_linear i j hp,rfl⟩
  intro v
  obtain ⟨⟨u,w⟩,hw,he⟩ := h W hx hs v
  exact ⟨w, (show u = v from he) ▸ hw⟩

lemma common_of_hermitian (h : P.Sᴴ = P.S) (g : Q.Sᴴ = Q.S)
    (hp : P.C = 0) (hq : Q.C = 0) : P.ClosedAdjoints Q x y := by
  rintro ⟨m,i,j⟩ p hv
  cases m
  · have he : (P.S i j)ᴴ = P.S j i := congrArg (fun M => M j i) h
    have hf : (Q.S i j)ᴴ = Q.S j i := congrArg (fun M => M j i) g
    simpa only [entry,he,hf] using common_linear j i hv
  · simp only [entry,hp,hq,Matrix.zero_apply,conjTranspose_zero,zero_mulVec]
    exact Submodule.zero_mem _

lemma linear_highest {a : d → ℝ} (hh : P.Sᴴ = P.S) (hc : P.C = 0)
    (hx : star x ⬝ᵥ x = 1) (ha : Extremal P.S x (fun i => (a i : ℂ))) :
    P.Highest (vectorState x) (pencilWeight (fun i => (a i : ℂ)) 0) := by
  refine highest hx ha ?_ (real_extremal ha hh) ?_
  · rw [hc]
    constructor <;> intros <;> simp
  · rw [hc,conjTranspose_zero,star_zero]
    constructor <;> intros <;> simp

end Pencil

set_option maxHeartbeats 600000 in
theorem linear_embedding {X : Matrix d d (Matrix ι ι ℂ)}
    {Y : Matrix d d (Matrix κ κ ℂ)} {x : ι → ℂ} {y : κ → ℂ}
    {a : d → ℝ} {W : Submodule ℂ (κ → ℂ)}
    (hX : Xᴴ = X) (hY : Yᴴ = Y) (hx : Brackets X X) (hy : Brackets Y Y)
    (hu : star x ⬝ᵥ x = 1) (hv : star y ⬝ᵥ y = 1)
    (hp : Extremal X x (fun i => (a i : ℂ))) (hq : Extremal Y y (fun i => (a i : ℂ)))
    (hc : Cyclic X x) (hw : y ∈ W) (hs : Stable W Y) :
    ∃ U : Matrix κ ι ℂ, Uᴴ * U = 1 ∧ (∀ i j, U * X i j = Y i j * U) ∧
      ∀ v, U *ᵥ v ∈ W := by
  let P : Pencil d (Matrix ι ι ℂ) := ⟨X,0⟩
  let Q : Pencil d (Matrix κ κ ℂ) := ⟨Y,0⟩
  have r : RTT P.S P.C := by exact ⟨hx,by intro i j k l; simp [P],by intro i j k l; simp [P]⟩
  have s : RTT Q.S Q.C := by exact ⟨hy,by intro i j k l; simp [Q],by intro i j k l; simp [Q]⟩
  have h₁ := Pencil.linear_highest (P:=P) hX rfl hu hp
  have h₂ := Pencil.linear_highest (P:=Q) hY rfl hv hq
  have he := Pencil.equal_moments_of_highest r s h₁ h₂
  have hz : Stable W Q.C := by
    intro i j w _
    simp [Q]
  obtain ⟨U,h₃,h₄⟩ := Pencil.embedding_of_moments (P:=P) (Q:=Q) (x:=x) (y:=y) hw hs hz he
    (Pencil.common_of_hermitian (P:=P) (Q:=Q) hX hY rfl rfl) (Pencil.common_of_cyclic (P:=P) hc Q y)
  exact ⟨U,h₃.isometry,h₃.linear,h₄⟩

end Kpz.Profile.Scatter
