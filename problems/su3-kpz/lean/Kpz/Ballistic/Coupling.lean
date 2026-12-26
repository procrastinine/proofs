import Kpz.Ballistic.Jet
import Kpz.ThermalCurrent.VertexTrain

/-!
# Boundary terms of a differentiable gate

The two logarithmic derivatives of a unitary matrix are Hermitian
after multiplication by i. The local train relation gives a finite
train with exactly these terms at its ends.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian
variable {η : Bond d} {β : ℝ} {ψ q : One d} {X E : Term α d} {b : Bool}
variable {R : Gate α d} {Q P : Matrix α α ℂ}
variable (F : ℝ → Gate α d) (u : ℝ)

def gateFn (u : ℝ) := (F u).R

def coupling (b : Bool) (u : ℝ) : Term α d :=
  Complex.I • (if b then deriv (gateFn F) u * (F u).Rᴴ
    else (F u).Rᴴ * deriv (gateFn F) u)

/-- The train equation need only hold in a neighborhood of the chosen parameter. -/
structure Regular (η : Bond d) (F : ℝ → Gate α d) (u : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 (gateFn F) u
  relation : ∃ h, η.h = toCfg h ∧ ∀ᶠ t in 𝓝 u, TraceTrain.Relation h (F t) (deriv (gateFn F) t)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {f : ℝ → Matrix ι ι ℂ} {Y : Matrix ι ι ℂ} {t : ℝ}

lemma commute_deriv (hd : DifferentiableAt ℝ f t) (h : ∀ᶠ z in 𝓝 t, Commute (f z) Y) :
    Commute (deriv f t) Y :=
  (hd.hasDerivAt.mul_const Y).unique
    ((hd.hasDerivAt.const_mul Y).congr_of_eventuallyEq (h.mono fun _ hz => hz.eq))

lemma log_herm (hd : DifferentiableAt ℝ f t) (h : ∀ z, (f z)ᴴ * f z = 1) :
    (Complex.I • ((f t)ᴴ * deriv f t))ᴴ = Complex.I • ((f t)ᴴ * deriv f t) := by
  have hz : HasDerivAt (fun z => (f z)ᴴ * f z) 0 t := by
    rw [funext h]
    exact hasDerivAt_const _ _
  have he : (deriv f t)ᴴ * f t + (f t)ᴴ * deriv f t = 0 :=
    (hd.hasDerivAt.star.mul hd.hasDerivAt).unique hz
  rw [conjTranspose_smul,conjTranspose_mul,conjTranspose_conjTranspose,
    Complex.star_def,Complex.conj_I,eq_neg_of_add_eq_zero_left he,neg_smul,smul_neg,neg_neg]
end

variable {F u}
omit [NeZero d] [Nonempty α] in
lemma coupling_herm (hd : DifferentiableAt ℝ (gateFn F) u) (b : Bool) :
    (coupling F b u)ᴴ = coupling F b u := by
  have h := log_herm hd (fun z => (F z).unit_left)
  cases b
  · exact h
  · have he : coupling F true u = (F u).R * coupling F false u * (F u).Rᴴ := by
      simp only [coupling,↓reduceIte,Bool.false_eq_true,Matrix.mul_smul,Matrix.smul_mul]
      rw [← Matrix.mul_assoc,(F u).unit_right,Matrix.one_mul]
    rw [he,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      show (coupling F false u)ᴴ = coupling F false u from h,Matrix.mul_assoc]

omit [NeZero d] [Nonempty α] in
lemma coupling_commute (hd : DifferentiableAt ℝ (gateFn F) u) {Q : Term α d}
    (h : ∀ᶠ z in 𝓝 u, Commute (F z).R Q) (b : Bool) :
    Commute (coupling F b u) Q := by
  have hu : Commute (F u).Rᴴ Q := by
    have he := congrArg (fun M => (F u).Rᴴ * M * (F u).Rᴴ) h.self_of_nhds.eq
    rw [← Matrix.mul_assoc,(F u).unit_left,Matrix.one_mul,Matrix.mul_assoc (F u).Rᴴ,
      Matrix.mul_assoc Q,(F u).unit_right,Matrix.mul_one] at he
    exact he.symm
  have hv := commute_deriv hd h
  cases b
  · exact (hu.mul_left hv).smul_left _
  · exact (hv.mul_left hu).smul_left _

namespace Regular
variable (h : Regular η F u)
include h

omit [Nonempty α] in
lemma diff : DifferentiableAt ℝ (gateFn F) u := h.smooth.differentiableAt (by decide)

omit [Nonempty α] in
lemma differentiable (b : Bool) : DifferentiableAt ℝ (coupling F b) u := by
  have hd : ContDiffAt ℝ 1 (deriv (gateFn F)) u := h.smooth.derivWithin le_rfl
  have hr := hd.differentiableAt (by decide)
  cases b
  · exact (h.diff.star.mul hr).const_smul Complex.I
  · exact (hr.mul h.diff.star).const_smul Complex.I

omit [Nonempty α] in
lemma slide : ∀ᶠ v in 𝓝 u, ∀ n : ℕ, SemiconjBy (F v).Ug
    (free η α n + thA (endSite false n) (coupling F false v))
    (free η α n + thA (endSite true n) (coupling F true v)) := by
  obtain ⟨k,hk,ht⟩ := h.relation
  filter_upwards [ht] with v hv n
  have e := hv.interval hk n
  have he := Train.slide_of_tel (w:=1) (e.trans (by rw [Complex.ofReal_one,one_smul]))
  rw [Complex.ofReal_one,mul_one] at he
  simp only [coupling,↓reduceIte,Bool.false_eq_true,map_smul]
  exact he

lemma exists_train :
    ∃ T : Train η (F u), ∀ n b, T.C n b = thA (endSite b n) (coupling F b u) := by
  obtain ⟨k,hk,ht⟩ := h.relation
  obtain ⟨T,_,hT⟩ := ht.self_of_nhds.train_data hk
  refine ⟨T,fun n b => ?_⟩
  rw [hT,← map_smul]
  change Train.herm (thA _ (coupling F b u)) = _
  rw [Train.herm,← thA_conjTranspose,coupling_herm h.diff,← two_smul ℂ,inv_smul_smul₀ (by norm_num)]

end Regular

end Kpz.Ballistic
