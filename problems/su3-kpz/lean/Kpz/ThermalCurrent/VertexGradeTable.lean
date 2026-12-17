import Kpz.ThermalCurrent.VertexRootSite
import Kpz.Yangian.RootOrbit

/-!
# Reading the grading directly from the physical eigenspaces

Every Levi highest label occurs at a nonnegative integral distance
from the top. To check for one constituent per grade, it is enough
to test multiplicity and injectivity of the grade on the labels that
actually occur. No table of weights or bound on the grades is needed.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate ComplexOrder MatrixOrder

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Kpz.ThermalRegister Kpz.ThermalVertex

variable {L I J : Type} [Fintype L] [Fintype I] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {P : PairSpectrum A V J} {root : J}


namespace SiteRay

variable {R : RootBasis V L J} {μ : L → ℝ} {x : Matrix (Fin d) Unit ℂ}

lemma lower_weight (hx : R.HighestColumn μ x)
    (hg : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1) (w : List J) :
    ∃ k : ℕ, R.linearH ω * (PowerWords.word R w * x) =
      (((ω ⬝ᵥ μ) - (k:ℝ):ℝ):ℂ) • (PowerWords.word R w * x) := by
  induction w with
  | nil =>
    refine ⟨0,?_⟩
    rw [show PowerWords.word R [] = 1 from rfl,Matrix.one_mul,
      RootBasis.linearH, Matrix.sum_mul, Nat.cast_zero, sub_zero]
    simp only [Matrix.smul_mul, hx.cartan, smul_smul, ← Finset.sum_smul,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    rfl
  | cons j w ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨n,hn⟩ : ∃ n : ℕ, R.values ω j = n := by
      rcases hg j with h | h
      · exact ⟨0,(show R.values ω j = 0 from h).trans Nat.cast_zero.symm⟩
      exact ⟨1,(show R.values ω j = 1 from h).trans Nat.cast_one.symm⟩
    refine ⟨k+n,?_⟩
    have he := R.linearH_lower ω j
    rw [ad_apply,hn] at he
    rw [PowerWords.word_cons, Matrix.mul_assoc (R.F j), ← Matrix.mul_assoc,
      sub_eq_iff_eq_add.mp he, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc,
      hk,Matrix.mul_smul,← add_smul]
    congr 1
    push_cast
    ring

lemma grade {η : L → ℝ} (hV : V.cT ≠ 0) (hx : R.HighestColumn μ x)
    (hg : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1)
    (hp : 0 < Module.finrank ℂ (R.leviHighest R.H R.E ω η)) :
    ∃ k : ℕ, ω ⬝ᵥ (μ - η) = k ∧ (k:ℝ) ≤ ω ⬝ᵥ μ + ‖R.linearH ω‖ := by
  obtain ⟨Y,hY,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show R.leviHighest R.H R.E ω η ≠ ⊥ by
      intro he; rw [he,finrank_bot] at hp; exact hp.false)
  let Z := Yᵀᴴ
  have hZ : Z ≠ 0 := by simp [Z, hne]
  have he (b) : Z * R.H b = (η b : ℂ) • Z := by
    have he := congrArg Matrix.conjTranspose (congrArg Matrix.transpose (hY.2 b))
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul,
      Matrix.conjTranspose_mul, R.herm, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal] using he
  have hz : Z * R.linearH ω = ((ω ⬝ᵥ η : ℝ):ℂ) • Z := by
    rw [RootBasis.linearH, Matrix.mul_sum]
    simp only [Matrix.mul_smul,he,smul_smul,← Finset.sum_smul,
      ← Complex.ofReal_mul,← Complex.ofReal_sum]
    rfl
  have hw : ∃ w : List J, Z * (PowerWords.word R w * x) ≠ 0 := by
    by_contra! hw
    let M := LinearMap.ker (mulLeftLinearMap Unit ℂ Z)
    have hword (w) : PowerWords.word R w * x ∈ M := hw w
    have h := PowerWords.columns (RootBasis.Lowered.all hx hV 1) hword Zᴴ []
    rw [show PowerWords.word R [] = 1 from rfl,Matrix.one_mul,Matrix.one_mul] at h
    exact hZ (Matrix.self_mul_conjTranspose_eq_zero.mp h)
  obtain ⟨w,hw⟩ := hw
  obtain ⟨k,hk⟩ := lower_weight hx hg w
  have heq : ω ⬝ᵥ η = ω ⬝ᵥ μ - (k:ℝ) := by
    apply Complex.ofReal_injective
    apply smul_left_injective ℂ hw
    dsimp only
    rw [← Matrix.smul_mul, ← hz, Matrix.mul_assoc, hk, Matrix.mul_smul]
  have hn : |ω ⬝ᵥ η| ≤ ‖R.linearH ω‖ := by
    have hne' := mt Matrix.conjTranspose_mul_self_eq_zero.mp hZ
    have h := norm_mul_le (Zᴴ * Z) (R.linearH ω)
    rw [Matrix.mul_assoc,hz,Matrix.mul_smul,norm_smul, Complex.norm_real,Real.norm_eq_abs,
      mul_comm _ ‖R.linearH ω‖] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hne')
  rw [dotProduct_sub]
  exact ⟨k,by linarith,by linarith [(abs_le.mp hn).1]⟩

end SiteRay

/-- In the eigenspace for the grading operator, retain just the
vectors killed by the grade-zero raising operators. -/
def gradeLines (R : RootBasis V L J) (ω : L → ℝ) (b : ℝ) :
    Submodule ℂ (Matrix Unit (Fin d) ℂ) where
  carrier := {y | (∀ j, R.values ω j = 0 → y * (R.E j)ᵀ = 0) ∧
    y * (R.linearH ω)ᵀ = (b : ℂ) • y}
  zero_mem' := by simp
  add_mem' := by
    rintro y z ⟨hy,hy'⟩ ⟨hz,hz'⟩
    constructor
    · intro j hj
      rw [Matrix.add_mul,hy j hj,hz j hj,add_zero]
    rw [Matrix.add_mul,hy',hz',smul_add]
  smul_mem' := by
    rintro z y ⟨hy,hy'⟩
    constructor
    · intro j hj
      rw [Matrix.smul_mul,hy j hj,smul_zero]
    rw [Matrix.smul_mul,hy',smul_comm]

namespace SiteRay

variable {R : RootBasis V L J} {μ η θ : L → ℝ} {x : Matrix (Fin d) Unit ℂ}

lemma line_le (R : RootBasis V L J) (ω η : L → ℝ) :
    R.leviHighest R.H R.E ω η ≤ gradeLines R ω (ω ⬝ᵥ η) := by
  intro y h
  refine ⟨h.1,?_⟩
  rw [RootBasis.linearH,Matrix.transpose_sum,Matrix.mul_sum]
  simp only [Matrix.transpose_smul,Matrix.mul_smul,h.2,smul_smul,
    ← Finset.sum_smul,← Complex.ofReal_mul,← Complex.ofReal_sum]
  rfl

lemma top_label (hx : R.HighestColumn μ x) (ω : L → ℝ) :
    0 < Module.finrank ℂ (R.leviHighest R.H R.E ω μ) := by
  have h : xᵀ ∈ R.leviHighest R.H R.E ω μ := by
    constructor
    · intro j _
      rw [← Matrix.transpose_mul,hx.raised,Matrix.transpose_zero]
    intro b
    rw [← Matrix.transpose_mul,hx.cartan,Matrix.transpose_smul]
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  exact ⟨⟨_,h⟩,fun he => hx.nonzero (Matrix.transpose_injective
    ((congrArg Subtype.val he).trans Matrix.transpose_zero.symm))⟩

lemma unique_label (hs : ∀ b, Module.finrank ℂ (gradeLines R ω b) ≤ 1)
    (hη : 0 < Module.finrank ℂ (R.leviHighest R.H R.E ω η))
    (hθ : 0 < Module.finrank ℂ (R.leviHighest R.H R.E ω θ)) (he : ω ⬝ᵥ η = ω ⬝ᵥ θ) :
    η = θ := by
  have h : R.leviHighest R.H R.E ω η = R.leviHighest R.H R.E ω θ := by
    rw [Submodule.eq_of_le_of_finrank_le (line_le R ω η) ((hs _).trans hη),
      Submodule.eq_of_le_of_finrank_le (line_le R ω θ) ((hs _).trans hθ),he]
  obtain ⟨Y,hY,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show R.leviHighest R.H R.E ω η ≠ ⊥ by
      intro he; rw [he,finrank_bot] at hη; exact hη.false)
  have hY' : Y ∈ R.leviHighest R.H R.E ω θ := h ▸ hY
  ext b
  exact Complex.ofReal_injective (smul_left_injective ℂ hne ((hY.2 b).symm.trans (hY'.2 b)))

lemma table_of_unique (hV : V.cT ≠ 0) (hx : R.HighestColumn μ x)
    (hg : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1)
    (hj : ∃ j, ω ⬝ᵥ R.rootWeight j = 1)
    (hs : ∀ ⦃η θ⦄, 0 < Module.finrank ℂ (R.leviHighest R.H R.E ω η) →
      0 < Module.finrank ℂ (R.leviHighest R.H R.E ω θ) → ω ⬝ᵥ η = ω ⬝ᵥ θ → η = θ) :
    ∃ (m : ℕ) (ν : Fin (m+1) → L → ℝ), ν 0 = μ ∧
      (∀ i, ω ⬝ᵥ (μ - ν i) = (i.val : ℝ)) ∧
      ∀ η, 0 < Module.finrank ℂ (R.leviHighest R.H R.E ω η) → ∃ i, η = ν i := by
  classical
  obtain ⟨m,hm⟩ := exists_nat_gt (ω ⬝ᵥ μ + ‖R.linearH ω‖)
  obtain ⟨j,hj⟩ := hj
  let P := fun (i : Fin (m+1)) η => 0 < Module.finrank ℂ (R.leviHighest R.H R.E ω η) ∧
    ω ⬝ᵥ (μ - η) = (i.val:ℝ)
  let ν := fun i => if h : ∃ η, P i η then h.choose else μ - (i.val:ℝ) • R.rootWeight j
  have hh (i : Fin (m+1)) (η) (h : P i η) : η = ν i := by
    have he : ∃ η, P i η := ⟨_,h⟩
    dsimp only [ν]
    rw [dite_eq_left he]
    apply hs h.1 he.choose_spec.1
    have heq := h.2.trans he.choose_spec.2.symm
    rwa [dotProduct_sub,dotProduct_sub,sub_right_inj] at heq
  refine ⟨m,ν,(hh 0 μ ⟨top_label hx ω,by simp⟩).symm,fun i => ?_,fun η h => ?_⟩
  · dsimp only [ν]
    split
    · next h => exact h.choose_spec.2
    rw [sub_sub_cancel,dotProduct_smul,hj,smul_eq_mul,mul_one]
  obtain ⟨k,hk,hk'⟩ := grade hV hx hg h
  have hl : k < m := by exact_mod_cast hk'.trans_lt hm
  exact ⟨⟨k,by omega⟩,hh _ _ ⟨h,hk⟩⟩

lemma table (hV : V.cT ≠ 0) (hx : R.HighestColumn μ x)
    (hg : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1)
    (hj : ∃ j, ω ⬝ᵥ R.rootWeight j = 1)
    (hs : ∀ b, Module.finrank ℂ (gradeLines R ω b) ≤ 1) :
    ∃ (m : ℕ) (ν : Fin (m+1) → L → ℝ), ν 0 = μ ∧
      (∀ i, ω ⬝ᵥ (μ - ν i) = (i.val : ℝ)) ∧
      ∀ η, 0 < Module.finrank ℂ (R.leviHighest R.H R.E ω η) → ∃ i, η = ν i :=
  table_of_unique hV hx hg hj (fun _ _ => unique_label hs)

theorem of_lines (h : RootFrame R ρ) (hx : R.HighestColumn μ x)
    (hw : Casimir.FullRank R.rootWeight)
    (hg : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1)
    (hl : ∃ j, ω ⬝ᵥ R.rootWeight j = 1 ∧ R.rootWeight j ⬝ᵥ R.rootWeight j = 2)
    (hs : ∀ b, Module.finrank ℂ (gradeLines R ω b) ≤ 1) :
    ∃ m : ℕ, ∃ ν : Fin (m+1) → L → ℝ, SiteRay R ω ρ ν := by
  obtain ⟨j,hj,he⟩ := hl
  have : Nonempty J := ⟨j⟩
  obtain ⟨m,ν,hν,hg',ht⟩ := table h.positive.ne' hx hg ⟨j,hj⟩ hs
  exact ⟨m,ν,h,⟨x,hν.symm ▸ hx⟩,hw,hg,⟨j,hj,he⟩,hν.symm ▸ hg',
    fun η => (Submodule.finrank_mono (line_le R ω η)).trans (hs _),ht⟩

end SiteRay
end Kpz.ThermalCurrent
