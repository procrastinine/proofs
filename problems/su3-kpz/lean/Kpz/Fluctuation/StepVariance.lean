import Kpz.Fluctuation.Steps

/-!
# Variance of a step probe

The step profile is Hermitian at every position. Its normalized
square trace gives a real nonnegative variance density. Rescaling
all pulses gives the characteristic function on the entire line.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open UniformSpace

open Kpz.ModeExclusion.Quantum

variable {Z : ℕ → Hs d} {F : Window d L}

variable {A B : Operator d}

open MeasureTheory WeakDual
open scoped IsMulCommutative ENNReal CompactlySupported

variable {V : Space d ≃ₗᵢ[ℂ] Space d}

variable {M : ℕ → ℕ} (hb : Located b) (hL : Sized L)

namespace Pulse

def dilate (r : ℝ) (p : Pulse d L) : Pulse d L where
  M := p.M
  fits := p.fits
  length := p.length
  scales := p.scales
  q := (r:ℂ) • p.q
  herm := by simp [p.herm]
  centered := by rw [ntr_smul,p.centered,mul_zero]

lemma linear_dilate (r : ℝ) (p : Pulse d L) :
    linear hb (dilate r p) = (r:ℂ) • linear hb p := by
  have hx := strong_field hb (L:=p.M) ⟨_,p.scales⟩ (trace_zero p.centered)
  refine Eq.trans ?_ (hx.vec_smul (r:ℂ))
  apply Strong.vec_congr
  exact field_smul _ _ _ _

lemma sumField_dilate (r : ℝ) (l : List (Pulse d L)) :
    sumField hb (l.map (dilate r)) = (r:ℂ) • sumField hb l := by
  induction l with
  | nil => rw [List.map_nil,sumField_nil,smul_zero]
  | cons p l ih => rw [List.map_cons,sumField_cons,sumField_cons,linear_dilate,ih,smul_add]

omit [NeZero d] in
lemma profile_cons (p : Pulse d L) (l : List (Pulse d L)) (y : ℝ) :
    profile (p::l) y = (if y ≤ p.length then p.q else 0) + profile l y := by simp [profile]

omit [NeZero d] in
lemma profile_dilate (r : ℝ) (l : List (Pulse d L)) (y : ℝ) :
    profile (l.map (dilate r)) y = (r:ℂ) • profile l y := by
  induction l with
  | nil => simp [profile]
  | cons p l ih =>
    rw [List.map_cons,profile_cons,profile_cons,ih,smul_add]
    change (if y ≤ p.length then (r:ℂ) • p.q else 0) + _ = _
    split <;> simp only [smul_zero]

omit [NeZero d] in
lemma profile_hermitian (l : List (Pulse d L)) (y : ℝ) :
    (profile l y)ᴴ = profile l y := by
  induction l with
  | nil => simp [profile]
  | cons p l ih =>
    rw [profile_cons,conjTranspose_add,ih]
    split <;> simp [p.herm]

omit [NeZero d] in
lemma variance_dilate (r : ℝ) (l : List (Pulse d L)) (a : ℝ) :
    variance (l.map (dilate r)) a = (r:ℂ)^2 * variance l a := by
  simp only [variance,profile_dilate,Matrix.smul_mul,Matrix.mul_smul,ntr_smul,
    ← mul_assoc,sq,integral_const_mul]

open scoped NNReal

def size (l : List (Pulse d L)) (a : ℝ) : ℝ≥0 :=
  ⟨∫ y in Set.Ioc 0 a, (ntr ((profile l y)ᴴ * profile l y)).re,
    integral_nonneg fun _ => re_ntr_conjTranspose_mul_self_nonneg _⟩

omit [NeZero d] in
lemma variance_eq_size (l : List (Pulse d L)) (a : ℝ) :
    variance l a = ((size l a:ℝ):ℂ) := by
  change variance l a = ((∫ y in Set.Ioc 0 a, (ntr ((profile l y)ᴴ * profile l y)).re : ℝ) : ℂ)
  unfold variance
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with y
  have h := ntr_conjTranspose (profile l y * profile l y)
  rw [conjTranspose_mul,profile_hermitian] at h
  rw [profile_hermitian]
  have he := congrArg Complex.im h
  rw [Complex.star_def,Complex.conj_im] at he
  apply Complex.ext
  · rw [Complex.ofReal_re]
  · rw [Complex.ofReal_im]
    linarith

theorem phase_integral (l : List (Pulse d L)) {a : ℝ}
    (ha : Tendsto (scale L) atTop (𝓝 a)) (r : ℝ) :
    ∫ ω, phase ((r:ℂ) • sumField hb l) ω ∂fieldLaw d =
      Complex.exp (-((size l a : ℝ) : ℂ) * (r:ℂ)^2 / 2) := by
  rw [← sumField_dilate,sum_characteristic hb _ ha,variance_dilate,variance_eq_size]
  congr 1
  ring

end Pulse

end Kpz.Fluctuation
