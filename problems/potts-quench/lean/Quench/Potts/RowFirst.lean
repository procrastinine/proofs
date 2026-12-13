module

public import Quench.Potts.RowMagnet

/-!
# Finding the first excitation on a simultaneous row line

The real leading vector of the spin has a nonzero matrix element.
Expanding that vector in any compatible complex row basis selects a
line with the very same energy and the charge prescribed by the probe.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Matrix FK

theorem common_component {X : Type*} [Fintype X]
    (b : OrthonormalBasis X ℂ (EuclideanSpace ℂ X)) (u v : X → ℂ) (h : u ⬝ᵥ v ≠ 0) :
    ∃ i, u ⬝ᵥ (b i).ofLp ≠ 0 ∧ star (b i).ofLp ⬝ᵥ v ≠ 0 := by
  by_contra! h0
  have he := congrArg (WithLp.ofLp (p := 2)) (b.sum_repr (WithLp.toLp 2 v))
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul,
    OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct] at he
  apply h
  rw [← he, dotProduct_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm v]
  by_cases hi : u ⬝ᵥ (b i).ofLp = 0
  · rw [hi, mul_zero]
  rw [h0 i hi, zero_mul]

variable {J C : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {s : Equiv.Perm J}

namespace RowLine

variable (L : RowLine C s)

theorem real_eigenvector :
    ∃ y : (J → C) → ℝ, y ≠ 0 ∧ H s *ᵥ y = L.energy • y := by
  obtain ⟨hr,hi⟩ := complex_eigen_iff.mp L.H_action
  by_cases h : (fun i => (L.v i).re) = 0
  · refine ⟨_, ?_, hi⟩
    intro he
    exact L.ne (funext fun i => Complex.ext (congrFun h i) (congrFun he i))
  exact ⟨_, h, hr⟩

theorem overlap_energy {v : (J → C) → ℂ} {e : ℝ}
    (he : (H s).map Complex.ofReal *ᵥ v = (e : ℂ) • v)
    (ho : star L.v ⬝ᵥ v ≠ 0) : L.energy = e := by
  have h := Matrix.dotProduct_mulVec (star L.v) ((H s).map Complex.ofReal)ᴴ v
  rw [← Matrix.star_mulVec, H_conjTranspose, he, L.H_action, star_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal] at h
  exact Complex.ofReal_injective (mul_right_cancel₀ ho h.symm)

end RowLine

namespace Vacuum

variable [Nonempty C] (Ω : Vacuum s C)

variable {σ : C → ℝ}

theorem first_le (F : Network.Ground.First (Network.Ground.ofVacuum Ω) σ)
    (L : RowLine C s) (he : Ω.energy < L.energy) : F.level ≤ L.energy := by
  obtain ⟨y,hy,hm⟩ := L.real_eigenvector
  exact F.minimal hy (by rw [Network.uniform_H]; exact hm) he

theorem first_component (F : Network.Ground.First (Network.Ground.ofVacuum Ω) σ)
    (f : C → ℂ) (hf : ∀ c, (f c).re = σ c)
    (b : OrthonormalBasis (J → C) ℂ (EuclideanSpace ℂ (J → C))) :
    ∃ i, Ω.uniformSpin f ⬝ᵥ (b i).ofLp ≠ 0 ∧
      ∀ L : RowLine C s, L.v = (b i).ofLp → L.energy = F.level := by
  let v := fun a => (F.vector a : ℂ)
  have hv : (H s).map Complex.ofReal *ᵥ v = (F.level : ℂ) • v := by
    have he : H s *ᵥ F.vector = F.level • F.vector := by
      rw [← Network.uniform_H]
      exact F.eigen
    rw [complex_eigen_iff]
    simp [v, he, show (fun _ : J → C => (0 : ℝ)) = 0 from rfl]
  have h : Ω.uniformSpin f ⬝ᵥ v ≠ 0 := by
    intro hz
    have h0 := congrArg Complex.re hz
    simp only [dotProduct, v, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, uniformSpin_re, hf, Complex.zero_re] at h0
    exact F.positive.ne' h0
  obtain ⟨i,hi,hv'⟩ := common_component b _ _ h
  refine ⟨i,hi,fun L hL => L.overlap_energy hv ?_⟩
  rw [hL]
  exact hv'

/-- A line of momentum zero and prescribed colour charge at the
first excited energy, with a nonzero matrix element. -/
theorem charged_first [Nonempty J] (hq : 2 ≤ q C) (e : Equiv.Perm C) (f : C → ℂ)
    {ζ : ℂ} (hc : ∀ a, f (e a) = ζ * f a)
    (hf : ∑ a, (f a).re = 0) (hn : (fun a => (f a).re) ≠ 0) :
    ∃ L : RowLine C s, Ω.energy < L.energy ∧
      (∀ K : RowLine C s, Ω.energy < K.energy → L.energy ≤ K.energy) ∧
      (relabel J e).map Complex.ofReal *ᵥ L.v = ζ • L.v ∧
      L.momentum = 0 ∧ Ω.uniformSpin f ⬝ᵥ L.v ≠ 0 := by
  obtain ⟨F⟩ := Network.Ground.first_exists (Network.Ground.ofVacuum Ω)
    (fun _ => one_pos) hq hf hn
  obtain ⟨b,hb⟩ := row_basis s e
  obtain ⟨i,hi,hF⟩ := Ω.first_component F f (fun _ => rfl) b
  obtain ⟨L,hL,he⟩ := hb i
  have hover : Ω.uniformSpin f ⬝ᵥ L.v ≠ 0 := by rw [hL]; exact hi
  refine ⟨L, ?_, ?_, ?_, L.spin_momentum Ω hover, hover⟩
  · rw [hF L hL]; exact F.excited
  · rw [hF L hL]; exact Ω.first_le F
  rw [he, L.spin_charge Ω e hc hover he]

end Vacuum

end Quench.Potts
