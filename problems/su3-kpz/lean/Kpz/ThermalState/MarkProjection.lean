import Kpz.ThermalState.MarkMoment

/-!
# Forgetting the second observed site

An insertion confined to the first marked block sees only its length
and the position of the first site inside it. At a renewal between
the sites, summing over the next block gives one. Regrouping by the
first length then gives equal weight to all its positions.
-/

noncomputable section
open Finset Filter Topology
namespace Kpz.ThermalState.Block

/-- A site in a block of length n+1 has position in Fin (n+1). -/
abbrev Position := Σ n : ℕ, Fin (n+1)

/-- Split off the last site in a block. -/
def splitLast : ((ℕ × ℕ) ⊕ ℕ) ≃ ℕ × ℕ where
  toFun
    | .inl (i,j) => (i,j+1)
    | .inr i => (i,0)
  invFun
    | (i,0) => .inr i
    | (i,j+1) => .inl (i,j)
  left_inv := by rintro (⟨i,j⟩|i) <;> rfl
  right_inv := by rintro ⟨i,(_|j)⟩ <;> rfl

/-- Equivalently specify the two margins of a site inside its block. -/
def margins : Position ≃ ℕ × ℕ where
  toFun p := (p.2.val, p.1-p.2.val)
  invFun p := ⟨p.1+p.2, ⟨p.1, by omega⟩⟩
  left_inv := by
    rintro ⟨n, ⟨i,hi⟩⟩
    have he : i+(n-i) = n := by omega
    exact Sigma.ext he (by
      have aux (k n : ℕ) (e : k = n) (h : i < k+1) (h' : i < n+1) :
          HEq (⟨i,h⟩ : Fin (k+1)) (⟨i,h'⟩ : Fin (n+1)) := by subst n; rfl
      exact aux _ _ he _ _)
  right_inv := by rintro ⟨i,j⟩; simp

theorem position_eq {n m i : ℕ} (h : n = m) (hn : i < n+1) (hm : i < m+1) :
    (⟨n, ⟨i,hn⟩⟩ : Position) = ⟨m, ⟨i,hm⟩⟩ := by subst m; rfl

def Mark.first : Mark → Position
  | .inl (i,j) => ⟨i+j+1, ⟨i, by omega⟩⟩
  | .inr (i,_) => ⟨i, ⟨i, by omega⟩⟩

namespace Law
variable (L : Law) {g : Position → ℂ} {z : ℂ}

theorem first_position
    (h : HasSum (fun m => (L.mark m:ℂ) * g (Mark.first m)) z) :
    HasSum (fun p : Position => (L.c:ℂ) * (L.w p.1:ℂ) * g p) z := by
  let f (m : Mark) := (L.mark m:ℂ) * g (Mark.first m)
  have hl : Summable (f ∘ Sum.inl) := h.summable.comp_injective Sum.inl_injective
  have hr : Summable (f ∘ Sum.inr) := h.summable.comp_injective Sum.inr_injective
  have he : (∑' p, f (.inl p)) + (∑' p, f (.inr p)) = z :=
    (Summable.tsum_sum hl hr).symm.trans h.tsum_eq
  let F (p : Position) := (L.c:ℂ) * (L.w p.1:ℂ) * g p
  let E := splitLast.trans margins.symm
  have hi (i : ℕ) : HasSum (fun j => f (.inr (i,j))) (F (E (.inr i))) := by
    have hw := Complex.hasSum_ofReal.mpr L.normalized
    rw [Complex.ofReal_one] at hw
    have hh := hw.mul_left (F (E (.inr i)))
    rw [mul_one] at hh
    refine hh.congr_fun fun j => ?_
    simp only [f, F, E, splitLast, margins, Mark.first, mark_crossing, Complex.ofReal_mul,
      Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      Nat.add_zero]
    ring
  have hj : HasSum (fun p => f (.inr p)) (∑' p, f (.inr p)) := hr.hasSum
  have hs : HasSum (F ∘ E) z := by
    rw [← he]
    refine HasSum.sum (hl.hasSum.congr_fun ?_) (hj.prod_fiberwise hi)
    rintro ⟨i,j⟩
    simp only [Function.comp_apply, f, F, E, splitLast, margins, Mark.first, mark_single,
      Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Complex.ofReal_mul,
      ← Nat.add_assoc]
    exact congrArg (fun p => (L.c:ℂ) * (L.w (i+j+1):ℂ) * g p)
      (position_eq (Nat.add_assoc i j 1).symm _ _)
  exact E.hasSum_iff.mp hs

theorem first_length
    (h : HasSum (fun m => (L.mark m:ℂ) * g (Mark.first m)) z) :
    HasSum (fun n => (L.w n:ℂ) * ∑ i : Fin (n+1), g ⟨n,i⟩) ((L.c:ℂ)⁻¹ * z) := by
  have hc := Complex.ofReal_ne_zero.mpr L.cpos.ne'
  have hs := (L.first_position h).mul_left ((L.c:ℂ)⁻¹)
  refine hs.sigma fun n => ?_
  simp only [mul_assoc, inv_mul_cancel_left₀ hc, Finset.mul_sum]
  exact hasSum_fintype _

end Law
end Kpz.ThermalState.Block
