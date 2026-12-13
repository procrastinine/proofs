module

public import Squeezing.FieldRotation

@[expose] public section


/-!
# Spatial isotropic exchange leaves collective XY-quench readouts invariant

The proof works on the N-qubit computational Hilbert space, for every vector
and every time, with arbitrary real couplings on any finite edge set.
Ferromagnetic couplings are the nonnegative subset.
-/

noncomputable section
namespace Squeezing.HybridQuench

open ChainOperators Exchange GuardHilbert
open scoped BigOperators InnerProductSpace

def permutation {N : ℕ} (p : Equiv.Perm (Fin N)) : Op N :=
  (permute p).toLinearIsometry.toContinuousLinearMap

def SpatiallyInvariant {N : ℕ} (A : Op N) : Prop := ∀ p, Commute (permutation p) A

private theorem flip_relabels {N : ℕ} (p : Equiv.Perm (Fin N)) (i : Fin N) (ψ : Space N) :
    permute p (flipUnitary i ψ) = flipUnitary (p i) (permute p ψ) := by
  apply PiLp.ext
  intro x
  change ψ (fun j => if j=i then !(x (p j)) else x (p j)) =
      ψ (fun j => if p j=p i then !(x (p j)) else x (p j))
  apply congrArg (fun a : Config N => ψ a)
  funext j
  by_cases h : j=i
  · simp [h]
  · simp [h]

private theorem sx_relabels {N : ℕ} (p : Equiv.Perm (Fin N)) (i : Fin N) (ψ : Space N) :
    permute p (sx i ψ) = sx (p i) (permute p ψ) := by
  change permute p ((1/2:ℂ) • flipUnitary i ψ) = (1/2:ℂ) • flipUnitary (p i) (permute p ψ)
  rw [map_smul, flip_relabels]

private theorem transverse_relabels {N : ℕ} (p : Equiv.Perm (Fin N)) (i : Fin N)
    (u v : ℝ) (ψ : Space N) :
    permute p (transverseSite i u v ψ) = transverseSite (p i) u v (permute p ψ) := by
  apply PiLp.ext
  intro x
  have hf := congrArg (fun y : Space N => y x) (flip_relabels p i ψ)
  change z (fun j => x (p j)) i * ((v:ℂ)*ψ (fun j => x (p j)) +
    (-(u:ℂ)*Complex.I)*(permute p (flipUnitary i ψ)) x) =
    z x (p i) * ((v:ℂ)*ψ (fun j => x (p j)) +
    (-(u:ℂ)*Complex.I)*(flipUnitary (p i) (permute p ψ)) x)
  dsimp only at hf
  rw [hf]
  rfl

theorem jx_invariant (N : ℕ) : SpatiallyInvariant (jx N) := by
  intro p
  apply ContinuousLinearMap.ext
  intro ψ
  change permute p (jx N ψ) = jx N (permute p ψ)
  simp only [jx, sum_apply, map_sum, sx_relabels]
  exact Equiv.sum_comp p (fun i => sx i (permute p ψ))

theorem transverse_invariant (N : ℕ) (u v : ℝ) : SpatiallyInvariant (transverse N u v) := by
  intro p
  apply ContinuousLinearMap.ext
  intro ψ
  change permute p (transverse N u v ψ) = transverse N u v (permute p ψ)
  simp only [transverse, sum_apply, map_sum, transverse_relabels]
  exact Equiv.sum_comp p (fun i => transverseSite i u v (permute p ψ))

theorem commute_scalar {N : ℕ} {A B : Op N} (h : Commute A B) (c : ℂ) :
    Commute (c • A) B := by
  apply ContinuousLinearMap.ext; intro ψ
  change c • A (B ψ) = B (c • A ψ)
  rw [map_smul, show A (B ψ) = B (A ψ) from congrArg (fun f : Op N => f ψ) h.eq]

theorem spin_invariant (N : ℕ) (u v w : ℝ) :
    SpatiallyInvariant (FieldRotation.spin (N:=N) u v w) := by
  intro p
  exact (commute_scalar (jx_invariant N p).symm (u:ℂ)).symm.add_right (transverse_invariant N v w p)

def xy (N : ℕ) (κ : ℝ) : Op N :=
  ((-κ/(N:ℝ):ℝ):ℂ) • ((jx N)^2+(transverse N 1 0)^2)

theorem xy_invariant (N : ℕ) (κ : ℝ) : SpatiallyInvariant (xy N κ) := by
  intro p
  exact (commute_scalar (((jx_invariant N p).pow_right 2).add_right
    ((transverse_invariant N 1 0 p).pow_right 2)).symm _).symm

variable {N : ℕ} {Edge : Type*} [Fintype Edge]

def exchange (left right : Edge → Fin N) (J : Edge → ℝ) : Op N :=
  ∑ e, (J e:ℂ) • (1 - permutation (Equiv.swap (left e) (right e)))

private theorem swap_hermitian (i j : Fin N) (a b : Space N) :
    ⟪permutation (Equiv.swap i j) a,b⟫_ℂ = ⟪a,permutation (Equiv.swap i j) b⟫_ℂ := by
  have hinv : permute (Equiv.swap i j) (permute (Equiv.swap i j) b) = b := by
    apply PiLp.ext; intro x
    change b (fun k => x (Equiv.swap i j (Equiv.swap i j k))) = b x
    apply congrArg (fun a : Config N => b a)
    funext k
    exact congrArg x (Equiv.swap_apply_self _ _ _)
  have h := (permute (Equiv.swap i j)).inner_map_map a (permute (Equiv.swap i j) b)
  rwa [hinv] at h

theorem exchange_hermitian (left right : Edge → Fin N) (J : Edge → ℝ) (a b : Space N) :
    ⟪exchange left right J a,b⟫_ℂ = ⟪a,exchange left right J b⟫_ℂ := by
  simp only [exchange, sum_apply, smul_apply,
    sub_apply, one_apply_eq_self, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    Complex.conj_ofReal, swap_hermitian]

theorem exchange_commutes (left right : Edge → Fin N) (J : Edge → ℝ) (A : Op N)
    (hA : SpatiallyInvariant A) : Commute (exchange left right J) A := by
  unfold exchange
  apply Commute.sum_left
  intro e _
  exact commute_scalar ((Commute.one_left A).sub_left (hA (Equiv.swap (left e) (right e)))) _

/-- Exchange costs exactly half the weighted squared swap displacements. -/
theorem exchange_form (left right : Edge → Fin N) (J : Edge → ℝ) (ψ : Space N) :
    expval (exchange left right J) ψ =
      ∑ e, J e * (‖ψ - permute (Equiv.swap (left e) (right e)) ψ‖^2/2) := by
  simp only [expval, exchange, sum_apply, smul_apply,
    sub_apply, one_apply_eq_self, inner_sum,
    inner_smul_right, Complex.re_sum, Complex.re_ofReal_mul, inner_sub_right, Complex.sub_re]
  apply Finset.sum_congr rfl; intro e _
  apply congrArg (J e * ·)
  rw [norm_sub_sq (𝕜:=ℂ), (permute _).norm_map]
  have h := @norm_sq_eq_re_inner ℂ (Space N) _ _ _ ψ
  change ‖ψ‖^2 = (⟪ψ,ψ⟫_ℂ).re at h
  change (⟪ψ,ψ⟫_ℂ).re - (⟪ψ,permute _ ψ⟫_ℂ).re =
    (‖ψ‖^2 - 2*(⟪ψ,permute _ ψ⟫_ℂ).re + ‖ψ‖^2)/2
  linarith

theorem exchange_nonnegative (left right : Edge → Fin N) (J : Edge → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (ψ : Space N) : 0 ≤ expval (exchange left right J) ψ := by
  rw [exchange_form]
  exact Finset.sum_nonneg (fun e _ => mul_nonneg (hJ e) (by positivity))

theorem exchange_kills_symmetric (left right : Edge → Fin N) (J : Edge → ℝ)
    (ψ : Space N) (hψ : Symmetric fun x => ψ x) : exchange left right J ψ = 0 := by
  simp only [exchange, sum_apply, smul_apply,
    sub_apply, one_apply_eq_self]
  apply Finset.sum_eq_zero
  intro e _
  have hs : permutation (Equiv.swap (left e) (right e)) ψ = ψ :=
    PiLp.ext (fun x => hψ (Equiv.swap (left e) (right e)) x)
  rw [hs, sub_self,smul_zero]

/-- Removing all weighted exchange terms makes precisely zero difference to
    an invariant observable for any invariant baseline Hamiltonian. -/
theorem mean_eq (left right : Edge → Fin N) (J : Edge → ℝ) (H A : Op N)
    (hH : SpatiallyInvariant H) (hA : SpatiallyInvariant A) (ψ : Space N) (t : ℝ) :
    expval A (Protection.schrodinger (exchange left right J + H) t ψ) =
      expval A (Protection.schrodinger H t ψ) :=
  Protection.extra_commuting_hamiltonian _ _ _ (exchange_hermitian left right J)
    (exchange_commutes _ _ _ _ hH) (exchange_commutes _ _ _ _ hA) ψ t

/-- The full first and second moments of any collective spin quadrature are
    those of the collective easy-plane magnet, independently of spatial exchange. -/
theorem moments (left right : Edge → Fin N) (J : Edge → ℝ) (κ u v w : ℝ)
    (ψ : Space N) (t : ℝ) :
    let A := FieldRotation.spin (N:=N) u v w
    let hybridState := Protection.schrodinger (exchange left right J + xy N κ) t ψ
    let xyState := Protection.schrodinger (xy N κ) t ψ
    expval A hybridState = expval A xyState ∧ variance A hybridState = variance A xyState := by
  let A := FieldRotation.spin (N:=N) u v w
  have hA : SpatiallyInvariant A := spin_invariant N u v w
  have hs : SpatiallyInvariant (A.comp A) := fun p => (hA p).mul_right (hA p)
  have h1 := mean_eq left right J (xy N κ) A (xy_invariant N κ) hA ψ t
  have h2 := mean_eq left right J (xy N κ) (A.comp A) (xy_invariant N κ) hs ψ t
  exact ⟨h1, by unfold variance; rw [h1,h2]⟩

end Squeezing.HybridQuench
