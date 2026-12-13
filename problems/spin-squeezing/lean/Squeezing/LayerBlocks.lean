module

public import Squeezing.QuarticThermalSpectatorTensor
public import Squeezing.MixedEvolution

@[expose] public section

/-!
# A measured and an unmeasured layer of spins

The two registers use the ordinary spin Hilbert space, with the
measured sites first. A Hamiltonian diagonal in the hidden charge
basis is a family of operators on the measured spins. Fixing a
hidden word intertwines the full exponential with the corresponding
block exponential.
-/

noncomputable section
namespace Squeezing.Layer

open ChainOperators Exchange QuarticThermal.Spectator Mixed
open scoped InnerProductSpace

variable {N M : ℕ}

def slice (N : ℕ) (y : Config M) : Space (N+M) →L[ℂ] Space N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun x => v (Fin.append x y))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

theorem slice_apply (y : Config M) (v : Space (N+M)) (x : Config N) :
    slice N y v x = v (Fin.append x y) := rfl

theorem slice_ext {v w : Space (N+M)} (h : ∀ y : Config M, slice N y v = slice N y w) :
    v = w := by
  apply PiLp.ext
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv N M).surjective z
  exact congrArg (fun u : Space N => u x) (h y)

theorem slice_tensor (u : Space N) (v : Space M) (y : Config M) :
    slice N y (tensor u v) = v y • u := by
  apply PiLp.ext
  intro x
  rw [slice_apply,tensor_append,mul_comm]
  rfl

theorem slice_inner (u v : Space (N+M)) :
    ⟪u,v⟫_ℂ = ∑ y : Config M, ⟪slice N y u,slice N y v⟫_ℂ := by
  rw [PiLp.inner_apply,←Equiv.sum_comp (Fin.appendEquiv N M),Fintype.sum_prod_type,
    Finset.sum_comm]
  simp only [PiLp.inner_apply]
  rfl

def block (F : Config M → Op N) : Op (N+M) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun z =>
        let y := fun j => z (Fin.natAdd N j)
        F y (slice N y v) (fun i => z (Fin.castAdd M i)))
      map_add' := by
        intro v w
        apply PiLp.ext
        intro z
        simp only [map_add,PiLp.add_apply]
      map_smul' := by
        intro c v
        apply PiLp.ext
        intro z
        simp only [map_smul,PiLp.smul_apply,RingHom.id_apply] }

theorem slice_block (F : Config M → Op N) (y : Config M) (v : Space (N+M)) :
    slice N y (block F v) = F y (slice N y v) := by
  apply PiLp.ext
  intro x
  change F (fun j => Fin.append x y (Fin.natAdd N j))
    (slice N (fun j => Fin.append x y (Fin.natAdd N j)) v)
    (fun i => Fin.append x y (Fin.castAdd M i)) = _
  simp [Fin.append_left,Fin.append_right]

theorem block_tensor (F : Config M → Op N) (u : Space N) (y : Config M) :
    block F (tensor u (EuclideanSpace.single y 1)) =
      tensor (F y u) (EuclideanSpace.single y 1) := by
  apply slice_ext
  intro z
  rw [slice_block,slice_tensor,slice_tensor,map_smul]
  by_cases h : z=y
  · subst z
    rfl
  · simp [h]

theorem block_symmetric {F : Config M → Op N} (h : ∀ y, (F y).toLinearMap.IsSymmetric) :
    (block F).toLinearMap.IsSymmetric := by
  intro u v
  change ⟪block F u,v⟫_ℂ = ⟪u,block F v⟫_ℂ
  rw [slice_inner,slice_inner]
  apply Finset.sum_congr rfl
  intro y _
  rw [slice_block,slice_block]
  exact h y _ _

theorem exp_slice {H : Op (N+M)} {A : Op N} (y : Config M)
    (h : ∀ v, slice N y (H v) = A (slice N y v)) (v : Space (N+M)) :
    slice N y (NormedSpace.exp H v) = NormedSpace.exp A (slice N y v) := by
  have hp (k : ℕ) : slice N y ((H^k) v) = (A^k) (slice N y v) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ']
      change slice N y (H ((H^k) v)) = A ((A^k) (slice N y v))
      rw [h,ih]
  let L := (slice N y).comp (ContinuousLinearMap.apply ℂ (Space (N+M)) v)
  let R := ContinuousLinearMap.apply ℂ (Space N) (slice N y v)
  have h₁ := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) H).map L.toAddMonoidHom L.continuous
  have h₂ := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) A).map R.toAddMonoidHom R.continuous
  apply h₁.unique
  convert! h₂ using 1
  funext k
  change slice N y ((k.factorial:ℂ)⁻¹ • (H^k) v) = (k.factorial:ℂ)⁻¹ • (A^k) (slice N y v)
  rw [map_smul,hp]

theorem slice_propagator (F : Config M → Op N) (t : ℝ) (y : Config M) (v : Space (N+M)) :
    slice N y (propagator (block F) t v) = propagator (F y) t (slice N y v) := by
  apply exp_slice
  intro u
  rw [smul_apply,map_smul,slice_block,smul_apply]

end Squeezing.Layer
