module

public import Squeezing.WaveQuantumHPObservable

@[expose] public section

/-!
# Adjoints tested against finite occupation vectors
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open scoped InnerProductSpace ENNReal
open Complex (I)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} {e : HilbertBasis (Config ι) ℂ E}
variable {A B : Observable ι ℂ} {X Y : E →L[ℂ] E} {K : ℝ}

namespace HP
variable {i j : ι} {α β : ℕ → ℕ} {f g : ℕ → ℝ} {M : ℕ}

variable {u v : Config ι → ℂ} {a b L R : ℝ} {k r : ℕ}

variable {l : ι} {w : Config ι → ℝ} {c d : ℝ}

variable {J U : ℝ}

open Function (HasFiniteSupport)
variable {D F : Observable ι ℂ}

/-- The first input of this pairing will have finite support.
The second input can be an arbitrary sequence. -/
def pairing (u v : Config ι → ℂ) := ∑' m, star (u m)*v m

theorem pairing_sum (hu : HasFiniteSupport u) (v : Config ι → ℂ) :
    Summable (fun m => star (u m)*v m) := by
  apply summable_of_hasFiniteSupport
  apply Set.Finite.subset hu
  intro m hm
  change star (u m)*v m ≠ 0 at hm
  exact fun he => hm (by simp [show u m=0 from he])

theorem pairing_add (hu : HasFiniteSupport u) (hv : HasFiniteSupport v) (w : Config ι → ℂ) :
    pairing (u+v) w = pairing u w+pairing v w := by
  simp only [pairing,Pi.add_apply,star_add,add_mul]
  exact (pairing_sum hu _).tsum_add (pairing_sum hv _)

theorem pairing_add_right (hu : HasFiniteSupport u) (v w : Config ι → ℂ) :
    pairing u (v+w) = pairing u v+pairing u w := by
  simp only [pairing,Pi.add_apply,mul_add]
  exact (pairing_sum hu _).tsum_add (pairing_sum hu _)

theorem pairing_scale (u v : Config ι → ℂ) (z : ℂ) : pairing (z • u) v = pairing u (star z • v) := by
  simp only [pairing,Pi.smul_apply,smul_eq_mul,star_mul,mul_assoc]

theorem pairing_basis (e : HilbertBasis (Config ι) ℂ E) (m : Config ι) (v : Config ι → ℂ) :
    pairing (coeff e (e m)) v = v m := by
  classical
  unfold pairing
  rw [tsum_eq_single m]
  · simp [coeff_basis]
  intro n hn
  simp [coeff_basis,hn]

theorem pairing_basis_right (e : HilbertBasis (Config ι) ℂ E) (m : Config ι) (v : Config ι → ℂ) :
    pairing v (coeff e (e m)) = star (v m) := by
  classical
  unfold pairing
  rw [tsum_eq_single m]
  · simp [coeff_basis]
  intro n hn
  simp [coeff_basis,hn]

theorem finite_basis (e : HilbertBasis (Config ι) ℂ E) (m : Config ι) :
    HasFiniteSupport (coeff e (e m)) := by
  classical
  apply (Set.finite_singleton m).subset
  intro n hn
  exact by_contra fun he => hn (by rw [coeff_basis,ite_eq_right (show n ≠ m from he)])

structure Dual (A B : Observable ι ℂ) : Prop where
  finite : ∀ {u}, HasFiniteSupport u → HasFiniteSupport (A u)
  adjoint : ∀ {u}, HasFiniteSupport u → ∀ v, pairing (A u) v = pairing u (B v)

theorem Dual.add (h : Dual A B) (h' : Dual D F) : Dual (A+D) (B+F) := by
  refine ⟨?_,?_⟩
  · intro u hu
    exact ((h.finite hu).union (h'.finite hu)).subset (Function.support_add _ _)
  intro u hu v
  rw [LinearMap.add_apply,LinearMap.add_apply,pairing_add (h.finite hu) (h'.finite hu),
    pairing_add_right hu,h.adjoint hu,h'.adjoint hu]

theorem Dual.scale (h : Dual A B) (z : ℂ) : Dual (z • A) (star z • B) := by
  refine ⟨?_,?_⟩
  · intro u hu
    apply Set.Finite.subset (h.finite hu)
    intro m hm
    exact fun he => hm (by rw [LinearMap.smul_apply,Pi.smul_apply,show A u m=0 from he,smul_zero])
  intro u hu v
  rw [LinearMap.smul_apply,LinearMap.smul_apply,pairing_scale,h.adjoint hu,map_smul]

theorem Dual.real (h : Dual A A) (z : ℝ) : Dual ((z:ℂ) • A) ((z:ℂ) • A) := by
  simpa only [Complex.star_def,Complex.conj_ofReal] using h.scale z

theorem Dual.sub (h : Dual A B) (h' : Dual D F) : Dual (A-D) (B-F) := by
  have hh := h.add (h'.scale (-1))
  have he (G : Observable ι ℂ) : (-1:ℂ) • G = -G := by
    apply LinearMap.ext
    intro v
    funext m
    rw [LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,neg_one_mul]
    rfl
  rw [star_neg,star_one,he,he,←sub_eq_add_neg,←sub_eq_add_neg] at hh
  exact hh

theorem Dual.mul (h : Dual A B) (h' : Dual D F) : Dual (A*D) (F*B) := by
  refine ⟨fun hu => h.finite (h'.finite hu),?_⟩
  intro u hu v
  rw [mul_apply_eq_comp,mul_apply_eq_comp,h.adjoint (h'.finite hu),h'.adjoint hu]

theorem Dual.product (h : Dual A A) (h' : Dual B B) (hc : Commute A B) : Dual (A*B) (A*B) := by
  have hh := h.mul h'
  rwa [hc.symm.eq] at hh

theorem Dual.sandwich (h : Dual A A) (h' : Dual B B) : Dual (A*B*A) (A*B*A) := by
  have hh := (h.mul h').mul h
  rwa [←mul_assoc] at hh

theorem Dual.star [CompleteSpace E] (h : Dual A B)
    (hx : Realizes e A X) (hy : Realizes e B Y) : star X = Y := by
  apply star_eq e
  intro m n
  have hh := h.adjoint (finite_basis e m) (coeff e (e n))
  rw [pairing_basis_right,pairing_basis] at hh
  rw [hx.coeff_apply,hy.coeff_apply,←hh,star_star]

end HP
end Spin
end Squeezing.WaveQuantum
