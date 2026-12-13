module

public import Squeezing.RadiusSupport

@[expose] public section

/-!
# Embedding a polarized subsystem by adjoining polarized spins
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

open HybridProduct ThermalQuench

variable {n : ℕ}

def extendLabel (e : Fin n ↪ Fin N) (b : Config n) : Config N :=
  Function.extend e b (fun _ => true)

theorem extendLabel_at (e : Fin n ↪ Fin N) (b : Config n) (i : Fin n) :
    extendLabel e b (e i) = b i := e.injective.extend_apply _ _ _

theorem label_inj (e : Fin n ↪ Fin N) : Function.Injective (extendLabel e) := by
  intro b c h
  funext i
  rw [←extendLabel_at e b i,←extendLabel_at e c i,h]

theorem extendLabel_out (e : Fin n ↪ Fin N) (b : Config n) {i : Fin N}
    (hi : ¬∃ j, e j = i) : extendLabel e b i = true :=
  Function.extend_apply' _ _ _ hi

theorem extend_flip (e : Fin n ↪ Fin N) (b : Config n) (i : Fin n) :
    extendLabel e (flip i b) = flip (e i) (extendLabel e b) := by
  funext j
  by_cases hj : ∃ k, e k = j
  · obtain ⟨k,rfl⟩ := hj
    simp [extendLabel_at,ChainOperators.flip]
  have he : j ≠ e i := fun h => hj ⟨i,h.symm⟩
  simp [extendLabel_out _ _ hj,ChainOperators.flip,he]

theorem extend_up (e : Fin n ↪ Fin N) :
    extendLabel e (fun _ => true) = fun _ => true := by
  funext j
  by_cases hj : ∃ k, e k = j
  · obtain ⟨k,rfl⟩ := hj
    rw [extendLabel_at]
  exact extendLabel_out _ _ hj

theorem ket_up (N : ℕ) : ket (fun _ : Fin N => true) = plusX N := by
  apply PiLp.ext
  intro x
  rw [ket_coord]
  simp [basisPhase,sgn]

def embed (e : Fin n ↪ Fin N) : Space n →L[ℂ] Space N :=
  ∑ b : Config n, (innerSL ℂ (ket b)).smulRight (ket (extendLabel e b))

theorem embed_apply (e : Fin n ↪ Fin N) (v : Space n) :
    embed e v = ∑ b : Config n, ⟪ket b,v⟫_ℂ • ket (extendLabel e b) := by
  simp only [embed,sum_apply,ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]

theorem embed_ket (e : Fin n ↪ Fin N) (b : Config n) :
    embed e (ket b) = ket (extendLabel e b) := by
  simp [embed_apply,ket_inner]

theorem embed_plus (e : Fin n ↪ Fin N) : embed e (plusX n) = plusX N := by
  rw [←ket_up,embed_ket,extend_up,ket_up]

theorem embed_norm (e : Fin n ↪ Fin N) (v : Space n) : ‖embed e v‖ = ‖v‖ := by
  have h (b : Config n) : ⟪ket (extendLabel e b),embed e v⟫_ℂ = ⟪ket b,v⟫_ℂ := by
    rw [embed_apply,inner_sum]
    simp [inner_smul_right,ket_inner,(label_inj e).eq_iff]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),←DiffuseSpin.ket_parseval v]
  rw [congrArg (fun z => ⟪z,embed e v⟫_ℂ) (embed_apply e v),sum_inner,RCLike.re_to_complex,Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [inner_smul_left,h,mul_comm,←RCLike.inner_apply]
    exact (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm

theorem embed_site_ket (e : Fin n ↪ Fin N) (hs : Axis S) (i : Fin n) (b : Config n) :
    site S (e i) (embed e (ket b)) = embed e (site S i (ket b)) := by
  rw [embed_ket,site,site,smul_apply,smul_apply,map_smul]
  rcases hs with rfl | rfl | rfl
  · rw [MeanField.x_ket,MeanField.x_ket,map_smul,embed_ket,extendLabel_at]
  · rw [FieldGround.Layers.y_flip_site,FieldGround.Layers.y_flip_site,smul_apply,
      smul_apply,sy_action,sy_action,map_smul,map_smul,embed_ket,extend_flip,extendLabel_at]
  · rw [DiffuseSpin.z_flips,DiffuseSpin.z_flips,embed_ket,extend_flip]

theorem embed_site (e : Fin n ↪ Fin N) (hs : Axis S) (i : Fin n) (v : Space n) :
    site S (e i) (embed e v) = embed e (site S i v) := by
  obtain ⟨b,hb⟩ := ThermalTail.ket_basis n
  rw [←b.sum_repr v]
  simp only [map_sum,map_smul,hb,embed_site_ket e hs]

end Squeezing.Radius
