module

public import Quench.Three.Characters.TorusDerivatives
public import Quench.Potts.Marks.Matrix

/-!
# Colour inversion at fixed energy and momentum

A common orthonormal basis may be chosen with definite cyclic charge.
Changing every colour to its additive inverse gives a unitary pairing
between opposite charges, at exactly the same energy and momentum.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Modular

open Spectral
open scoped Classical Real

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {n : ℕ}
    {S : ∀ i, RowSpectrum Colour (N i)}

open Matrix
open scoped ComplexOrder
local notation "X" => (Fin n → Colour)

structure CycleBasis (n : ℕ) extends RowSpectrum Colour n where
  unit : toRowSpectrum.Orthonormal
  cycle : ∀ i, colourShift n 1 *ᵥ (line i).v = (line i).value (colourShift n 1) • (line i).v

theorem cycle_basis (n : ℕ) : Nonempty (CycleBasis n) := by
  obtain ⟨R,hr,h⟩ := RowSpectrum.exists_orthonormal Colour n (finRotate 3)
  rw [relabel_three] at h
  exact ⟨⟨R,hr,h⟩⟩

def CycleBasis.level (R : CycleBasis n) (i : X) : Level n := ⟨R.line i,R.cycle i⟩

def flipVector (v : X → ℂ) (a : X) := v (-a)

theorem flip_energy (L : RowLine Colour (finRotate n)) :
    (H (finRotate n)).map Complex.ofReal *ᵥ flipVector L.v =
      (L.energy:ℂ) • flipVector L.v := by
  funext a
  change _ = ((L.energy:ℂ) • L.v) (-a)
  rw [← L.H_action]
  simp only [mulVec,dotProduct,Matrix.map_apply]
  refine Fintype.sum_equiv (Equiv.neg X) _ _ fun b => ?_
  have he : H (finRotate n) (-a) (-b) = H (finRotate n) a b := by
    simp [H,recolour,δ]
  change _ = (H (finRotate n) (-a) (-b) : ℂ) * L.v (-b)
  rw [he]
  rfl

theorem perm_equal {I : Type*} [Fintype I] (p : Equiv.Perm I) (v w : I → ℂ)
    {a b : ℂ} (hv : ∀ x, v (p x) = a * v x) (hw : ∀ x, w (p x) = b * w x)
    (ho : star v ⬝ᵥ w ≠ 0) : a = b := by
  have h (u : I → ℂ) (z : ℂ) (hu : ∀ x, u (p x) = z * u x)
      (he : star v ⬝ᵥ u ≠ 0) : star a * z = 1 := by
    have hs := Equiv.sum_comp p (fun x => star (v x) * u x)
    simp only [hv,hu,star_mul'] at hs
    apply mul_right_cancel₀ he
    rw [one_mul,dotProduct,Finset.mul_sum]
    simp only [Pi.star_apply]
    exact (sum_congr rfl fun x _ => by ring).trans hs
  have hn : star v ⬝ᵥ v ≠ 0 := fun hx => ho (by rw [dotProduct_star_self_eq_zero.mp hx];simp)
  have he := h v a hv hn
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one he) (he.trans (h w b hw ho).symm)

theorem flip_momentum (L K : RowLine Colour (finRotate n))
    (ho : star L.v ⬝ᵥ flipVector K.v ≠ 0) : L.momentum = K.momentum := by
  let s := (finRotate n).symm
  let p := s.symm.arrowCongr (Equiv.refl Colour)
  have he (R : RowLine Colour (finRotate n)) (a : X) :
      R.v (p a) = R.value ((shift s).map Complex.ofReal) * R.v a := by
    exact (shift_apply s R.v a).symm.trans (congrFun R.physical_shift_eigen a)
  exact congrArg Complex.arg (perm_equal p L.v (flipVector K.v) (he L)
    (fun a => he K (-a)) ho)

theorem cycle_at (L : Level n) (a : X) :
    L.v (a-1) = L.charge * L.v a := by
  have he (b : X) : (fun i => b i + 1) = a ↔ b = a-1 := by
    change b + 1 = a ↔ _
    exact eq_sub_iff_add_eq.symm
  have h := congrFun L.cycle a
  change _ = L.charge * L.v a at h
  simpa only [Matrix.mulVec,dotProduct,colourShift,Matrix.of_apply,he,ite_mul,
    one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using h

theorem flip_charge (L K : Level n) (ho : star L.v ⬝ᵥ flipVector K.v ≠ 0) :
    L.charge = K.charge^2 := by
  refine perm_equal (Equiv.subRight (1:X)) L.v (flipVector K.v) (cycle_at L) ?_ ho
  intro a
  change K.v (-(a-1)) = K.charge^2 * K.v (-a)
  have he : (-(a-1)) - 1 = -a := by abel
  have hh := cycle_at K (-(a-1))
  rw [he] at hh
  rw [hh,← mul_assoc,← pow_succ,K.charge_cube,one_mul]

end Quench.Potts.Three.Modular
end
