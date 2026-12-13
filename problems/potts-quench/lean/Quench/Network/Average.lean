module

public import Quench.Network.Charged
public import Quench.Network.Separation

/-!
# The first eigenspace has no Fourier coefficient with total residue zero
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Network.Fourier

open scoped Classical
open Potts Matrix Filter Topology

variable {J E : Type*} {Q : ℕ} [NeZero Q] [Fintype J] [DecidableEq J]
local notation "R" => ZMod Q
local notation "X" => J → R

variable [Fintype E] {P : Network J E} {s : ZMod Q}

variable {e : ℝ} {v : (J → ZMod Q) → ℂ}


variable (Ω : Ground P (ZMod Q)) {σ : ZMod Q → ℝ}

variable (L : Ω.First σ) (hc : P.Connected) (hp : ∀ j, 0 < P.field j)
    (hq : 2 ≤ q (ZMod Q)) (hσ : ∑ a, σ a = 0) (hσ₀ : σ ≠ 0)

def rot (b : R) : Equiv.Perm (X) := (Equiv.refl J).arrowCongr (Equiv.addRight b)

def avg (v : X → ℂ) := ∑ b : R, v ∘ rot b

theorem Eigen.pull (h : Eigen P e v) (τ : Equiv.Perm (X))
    (hi : ∀ a b, P.H R (τ a) (τ b) = P.H R a b) :
    Eigen P e (v ∘ τ) := by
  obtain ⟨hr,hi'⟩ := complex_eigen_iff.mp h
  exact complex_eigen_iff.mpr ⟨permuted τ hi hr,permuted τ hi hi'⟩

theorem Eigen.avg (h : Eigen P e v) : Eigen P e (Fourier.avg v) := by
  rw [Eigen,Fourier.avg,mulVec_sum,Finset.smul_sum]
  exact sum_congr rfl fun b _ => h.pull (rot b) (P.H_colour (Equiv.addRight b))

omit [DecidableEq J] [Fintype J] in
theorem avg_fixed (v : X → ℂ) (a : X) (b : R) :
    avg v (fun i => a i+b) = avg v a := by
  simp only [avg,Finset.sum_apply,Function.comp_apply]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft b)]
  refine sum_congr rfl (fun c _ => congrArg v ?_)
  funext i
  exact add_assoc _ _ _

theorem avg_mul (v : X → ℂ) (k : Sector J (0:R)) :
    coeff (avg v) 0 k = Fintype.card R * coeff v 0 k := by
  have hx (b : R) : coeff (v ∘ rot b) 0 k = coeff v 0 k := by
    rw [coeff,coeff,mulVec,dotProduct,mulVec,dotProduct]
    conv_rhs => rw [← Equiv.sum_comp (rot b)]
    apply sum_congr rfl
    intro a _
    rw [entry,entry]
    change _ = wave k.val (fun j => a j+b) * _
    rw [rotate,k.property,zero_mul,AddChar.map_zero_eq_one,one_mul]
    rfl
  unfold avg
  change (table J Q *ᵥ ∑ b, v ∘ rot b) k.val = _
  rw [mulVec_sum,Finset.sum_apply]
  change ∑ b, coeff (v ∘ rot b) 0 k = _
  simp only [hx,sum_const,card_univ,nsmul_eq_mul]

include hc hp hq hσ hσ₀

theorem avg_zero (h : Eigen P L.level v) : avg v = 0 := by
  have hx {y : X → ℝ} (he : P.H R *ᵥ y = L.level • y)
      (hi : ∀ a b, y (fun i => a i+b) = y a) : y = 0 := by
    by_contra hy
    exact lt_irrefl _ (L.neutral_lt Ω hc hp hq hσ hσ₀ hy he L.excited hi)
  obtain ⟨hr,hi⟩ := complex_eigen_iff.mp h.avg
  have hr' := hx hr (fun a b => congrArg Complex.re (avg_fixed v a b))
  have hi' := hx hi (fun a b => congrArg Complex.im (avg_fixed v a b))
  exact funext fun a => Complex.ext (congrFun hr' a) (congrFun hi' a)

theorem neutral_zero (h : Eigen P L.level v) : coeff v 0 = 0 := by
  funext k
  have hm := avg_mul v k
  rw [avg_zero Ω L hc hp hq hσ hσ₀ h] at hm
  have hz : coeff (0 : X → ℂ) 0 k = 0 := by simp [coeff]
  rw [hz] at hm
  exact (mul_eq_zero.mp hm.symm).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end Quench.FK.Network.Fourier
end
