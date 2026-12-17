import Kpz.Profile.ScatterSectorOperators

/-!
# Complete resolution by highest weights

The set of actual highest weights is finite, since each diagonal
entry lies in a finite spectrum. No multiplicity assumption is made.
-/

noncomputable section

open Matrix Kpz.Lax Finset
open scoped ComplexOrder

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {X Y : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)}
  {μ ν : Fin d → ℂ} {x y : ι → ℂ}

namespace Sectors

def labels (X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)) :=
  {μ : Fin d → ℂ | ∃ x : ι → ℂ, x ≠ 0 ∧ Extremal X x μ}

abbrev Label (X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)) := ↥(labels X)

omit [DecidableEq ι] in
lemma finite (X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)) : (labels X).Finite := by
  have hf := Set.Finite.pi' (fun i => eigenvaluesIn_finite (X i i) ⊤)
  refine hf.subset ?_
  rintro μ ⟨x,hn,h⟩ i
  exact ⟨x,Submodule.mem_top,hn,h.diag i⟩

instance (X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)) : Fintype (Label X) :=
  (finite X).fintype

lemma nonzero (j : Label X) : P X j.val ≠ 0 := by
  obtain ⟨v,hv,h⟩ := j.property
  intro hz
  exact hv (by simpa only [hz,zero_mulVec] using (fixes h).symm)

lemma complete (hb : Brackets X X) (hh : Xᴴ = X) :
    ∑ j : Label X, P X j.val = 1 := by
  apply sub_eq_zero.mp
  apply test hb hh
  · intro i j
    change (_ - _) * _ = _ * (_ - _)
    rw [sub_mul,mul_sub,sum_mul,mul_sum,one_mul,mul_one]
    exact congrArg (· - X i j) (sum_congr rfl fun r _ => (comm hb hh r.val i j).eq)
  intro x hn μ h
  let j : Label X := ⟨μ,x,hn,h⟩
  rw [sub_mulVec,one_mulVec,sub_eq_zero,sum_mulVec,sum_eq_single j]
  · exact fixes h
  · intro k _ hk
    exact kills hh h (fun e => hk (Subtype.ext e.symm))
  · simp

lemma label_real (hh : Xᴴ = X) (j : Label X) (i : Fin d) :
    j.val i = ((j.val i).re : ℂ) := by
  obtain ⟨x,hn,h⟩ := j.property
  have he := self_real hh h hn i
  rw [Complex.star_def] at he
  exact (Complex.conj_eq_iff_re.mp he).symm

lemma real_injective (hh : Xᴴ = X) :
    Function.Injective (fun j : Label X => fun i => (j.val i).re) := by
  intro j k he
  apply Subtype.ext
  funext i
  exact (label_real hh j i).trans ((congrArg Complex.ofReal (congrFun he i)).trans
    (label_real hh k i).symm)

end Sectors
end Kpz.Profile.Scatter
