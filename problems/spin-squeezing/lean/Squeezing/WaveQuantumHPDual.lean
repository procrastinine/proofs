module

public import Squeezing.WaveQuantumHPWeak

@[expose] public section

/-!
# Adjoints of the canonical and physical spin letters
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

theorem mult_dual (w : Config ι → ℝ) : Dual (mult w) (mult w) := by
  refine ⟨?_,?_⟩
  · intro u hu
    apply Set.Finite.subset hu
    intro m hm
    exact fun he => hm (by rw [mult_apply,show u m=0 from he,mul_zero])
  intro u _ v
  unfold pairing
  apply tsum_congr
  intro m
  rw [mult_apply,mult_apply,star_mul,show star (w m:ℂ) = (w m:ℂ) by simp,mul_assoc]

theorem shift_dual (i : ι) (h₀ : g 0 = 0) (he : ∀ n, g (n+1) = f n) :
    Dual (shift i (fun n => n+1) f) (shift i (fun n => n-1) g) ∧
    Dual (shift i (fun n => n-1) g) (shift i (fun n => n+1) f) := by
  let P := shift i (fun n => n+1) f
  let Q := shift i (fun n => n-1) g
  have hp (v : Config ι → ℂ) (m : Config ι) : P v m = (f (m i):ℂ)*v (raise i m) := rfl
  have hq (v : Config ι → ℂ) (m : Config ι) : Q v m = (g (m i):ℂ)*v (lower i m) := rfl
  have supp (v : Config ι → ℂ) (m : Config ι) (hm : Q v m ≠ 0) : 0 < m i := by
    by_contra! hh
    exact hm (by rw [hq,Nat.eq_zero_of_le_zero hh,h₀,Complex.ofReal_zero,zero_mul])
  change Dual P Q ∧ Dual Q P
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro u hu
    apply Set.Finite.subset (Set.Finite.image (lower i) hu)
    intro m hm
    exact ⟨raise i m,fun hz => hm (by rw [hp,show u (raise i m)=0 from hz,mul_zero]),lower_raise _ _⟩
  · intro u _ v
    have hh : Function.support (fun m => star (u m)*Q v m) ⊆ Set.range (raise i) := by
      intro m hm
      exact ⟨lower i m,raise_lower _ _ (supp v m (fun he => hm (by simp [he])))⟩
    unfold pairing
    rw [←(raise_injective i).tsum_eq hh]
    apply tsum_congr
    intro m
    rw [hp,hq,raise_at,he,lower_raise,star_mul,show star (f (m i):ℂ) = (f (m i):ℂ) by simp,
      mul_assoc]
  · intro u hu
    apply Set.Finite.subset (Set.Finite.image (raise i) hu)
    intro m hm
    exact ⟨lower i m,fun hz => hm (by rw [hq,show u (lower i m)=0 from hz,mul_zero]),
      raise_lower _ _ (supp u m hm)⟩
  intro u _ v
  have hh : Function.support (fun m => star (Q u m)*v m) ⊆ Set.range (raise i) := by
    intro m hm
    exact ⟨lower i m,raise_lower _ _ (supp u m (fun he => hm (by simp [he])))⟩
  unfold pairing
  rw [←(raise_injective i).tsum_eq hh]
  apply tsum_congr
  intro m
  rw [hp,hq,raise_at,he,lower_raise,star_mul,show star (f (m i):ℂ) = (f (m i):ℂ) by simp,
    mul_assoc]

theorem ladder_dual (M : ℕ) (i : ι) :
    Dual (plus M i) (minus M i) ∧ Dual (minus M i) (plus M i) :=
  shift_dual i (reverse_zero M) (reverse_succ M)

theorem canonical_dual (i : ι) :
    Dual (onSite i down) (onSite i up) ∧ Dual (onSite i up) (onSite i down) := by
  rw [onSite_raise,onSite_lower]
  exact shift_dual _ (by simp) (by intro n; rw [Nat.cast_succ])

theorem free_dual (i : ι) (a : Bool) : Dual (freeField i a) (freeField i a) := by
  obtain ⟨hd,hu⟩ := canonical_dual i
  have hh := (hd.scale (phase a)).add (hu.scale (star (phase a)))
  rw [star_star,add_comm (star (phase a) • _)] at hh
  rw [freeField,free,quadrature,map_add,map_smul,map_smul,letter,letter]
  exact hh

theorem matrix_dual (M : ℕ) (i : ι) (a : Axis) : Dual (matrix M i a) (matrix M i a) := by
  have hs : Dual (cartesian (axial M i) (plus M i) (minus M i) a)
      (cartesian (axial M i) (plus M i) (minus M i) a) := by
    obtain ⟨hp,hq⟩ := ladder_dual M i
    cases a
    · have he : axial M i = mult (fun m => level M (m i)) :=
        LinearMap.ext fun v => funext fun m => axial_apply _ _ v m
      rw [cartesian,he]
      exact mult_dual _
    · have hh := hp.add hq
      rw [add_comm (minus M i)] at hh
      exact hh
    have hh := (hp.sub hq).scale (-I)
    rw [Complex.star_def,map_neg,Complex.conj_I,neg_neg,←neg_sub (plus M i),smul_neg,
      ←neg_smul] at hh
    exact hh
  have hh := hs.real (M:ℝ)⁻¹
  rw [Complex.ofReal_inv,Complex.ofReal_natCast] at hh
  exact hh

theorem actual_dual (hm : 0 < M) (i : ι) (a : Bool) : Dual (actual M i a) (actual M i a) := by
  rw [actual_formula hm]
  exact (matrix_dual _ _ _).real _

end HP
end Spin
end Squeezing.WaveQuantum
