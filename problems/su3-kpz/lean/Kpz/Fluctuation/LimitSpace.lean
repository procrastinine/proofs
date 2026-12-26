import Kpz.Fluctuation.Covariance

/-!
# A Hilbert space for fluctuation limits

The matrix products at one scale need not commute. Their limiting
inner products give a positive semidefinite form on strongly convergent
sequences. In its Hilbert space two sequences represent the same vector
exactly when the norm of their difference tends to zero.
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

def streams (d : ℕ) [NeZero d] : Submodule ℂ (ℕ → Hs d) where
  carrier := {X | Strong X}
  zero_mem' := strong_zero
  add_mem' hx hy := Strong.add hx hy
  smul_mem' z _ hx := Strong.smul hx z

def pairing (x y : streams d) : ℂ :=
  limUnder atTop (fun N => ⟪x.val N,y.val N⟫_ℂ)

lemma pairing_limit (x y : streams d) :
    Tendsto (fun N => ⟪x.val N,y.val N⟫_ℂ) atTop (𝓝 (pairing x y)) := by
  obtain ⟨z,hz⟩ := Strong.inner_limit x.property y.property
  rwa [pairing,hz.limUnder_eq]

def Pre (d : ℕ) [NeZero d] := ↥(streams d)

instance : AddCommGroup (Pre d) := inferInstanceAs (AddCommGroup (streams d))
instance : Module ℂ (Pre d) := inferInstanceAs (Module ℂ (streams d))

def intoPre (d : ℕ) [NeZero d] : streams d ≃ₗ[ℂ] Pre d := LinearEquiv.refl ℂ _

abbrev limitForm (d : ℕ) [NeZero d] : PreInnerProductSpace.Core ℂ (Pre d) where
  inner x y := pairing ((intoPre d).symm x) ((intoPre d).symm y)
  conj_inner_symm x y := by
    refine tendsto_nhds_unique ((continuous_star.continuousAt.tendsto.comp (pairing_limit _ _)).congr fun N => ?_) (pairing_limit _ _)
    exact inner_conj_symm _ _
  re_inner_nonneg x := by
    apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (pairing_limit _ _))
    exact .of_forall fun N => inner_self_nonneg (𝕜:=ℂ)
  add_left x y z := by
    rw [map_add]
    refine tendsto_nhds_unique (pairing_limit _ _)
      (((pairing_limit _ _).add (pairing_limit _ _)).congr fun N => ?_)
    exact (inner_add_left _ _ _).symm
  smul_left x y z := by
    rw [map_smul]
    refine tendsto_nhds_unique (pairing_limit _ _)
      (((pairing_limit _ _).const_mul _).congr fun N => ?_)
    exact (inner_smul_left _ _ _).symm

instance : SeminormedAddCommGroup (Pre d) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := limitForm d)
instance : InnerProductSpace ℂ (Pre d) := InnerProductSpace.ofCore (limitForm d)

/-- The Hilbert space of the field at the product trace. -/
abbrev Space (d : ℕ) [NeZero d] := Completion (Pre d)

def includeStream (d : ℕ) [NeZero d] : streams d →ₗ[ℂ] Space d :=
  (Completion.toComplₗᵢ : Pre d →ₗᵢ[ℂ] Space d).toLinearMap.comp (intoPre d).toLinearMap

lemma stream_dense (d : ℕ) [NeZero d] : DenseRange (includeStream d) := by
  show DenseRange ((fun z : Pre d => (z : Space d)) ∘ (intoPre d))
  exact Completion.denseRange_coe.comp (intoPre d).surjective.denseRange
    (Completion.continuous_coe (Pre d))

def Strong.vec (h : Strong X) : Space d := includeStream d ⟨X,h⟩

lemma Strong.vec_inner (hx : Strong X) (hy : Strong Y) :
    Tendsto (fun N => ⟪X N,Y N⟫_ℂ) atTop (𝓝 ⟪hx.vec,hy.vec⟫_ℂ) := by
  change Tendsto _ _ (𝓝 ⟪((intoPre d ⟨X,hx⟩) : Space d),((intoPre d ⟨Y,hy⟩) : Space d)⟫_ℂ)
  rw [Completion.inner_coe]
  exact pairing_limit ⟨X,hx⟩ ⟨Y,hy⟩

lemma Strong.vec_norm (hx : Strong X) : Tendsto (fun N => ‖X N‖) atTop (𝓝 ‖hx.vec‖) := by
  rw [norm_eq_sqrt_re_inner (𝕜:=ℂ) hx.vec]
  refine (Complex.continuous_re.continuousAt.tendsto.comp (hx.vec_inner hx)).sqrt.congr fun N => ?_
  exact (norm_eq_sqrt_re_inner (𝕜:=ℂ) (X N)).symm

lemma Strong.vec_add (hx : Strong X) (hy : Strong Y) :
    (hx.add hy).vec = hx.vec + hy.vec := map_add (includeStream d) ⟨X,hx⟩ ⟨Y,hy⟩

lemma Strong.vec_sub (hx : Strong X) (hy : Strong Y) :
    (hx.sub hy).vec = hx.vec - hy.vec := map_sub (includeStream d) ⟨X,hx⟩ ⟨Y,hy⟩

set_option maxHeartbeats 800000 in
lemma Strong.vec_smul (hx : Strong X) (c : ℂ) :
    (hx.smul c).vec = c • hx.vec := by
  exact (map_smul (includeStream d) c (⟨X,hx⟩ : streams d))

lemma Strong.vec_distance (hx : Strong X) (hy : Strong Y) :
    Tendsto (fun N => ‖X N-Y N‖) atTop (𝓝 ‖hx.vec-hy.vec‖) := by
  rw [← hx.vec_sub hy]
  exact (hx.sub hy).vec_norm

lemma Strong.vec_eq (hx : Strong X) (hy : Strong Y) :
    hx.vec = hy.vec ↔ Tendsto (fun N => ‖X N-Y N‖) atTop (𝓝 0) := by
  have h := hx.vec_distance hy
  exact ⟨fun he => by simpa only [he,sub_self,norm_zero] using h,
    fun he => sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique h he))⟩

lemma Strong.vec_congr (hx : Strong X) (hy : Strong Y) (he : ∀ N, X N = Y N) :
    hx.vec = hy.vec := by cases funext he; rfl

end Kpz.Fluctuation
