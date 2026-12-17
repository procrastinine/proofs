import Kpz.ThermalFlow.MagnonBond

/-!
# A simple spin flip in a nontrivial irreducible site

In a normalized root system the hopping coefficient is the inverse
of the pairing of the highest weight and the simple root. Rescaling
the Cartan metric multiplies this expression by the square of the
normalization factor when returning to the original Hamiltonian.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian.Magnon

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K}
    {x : Matrix (Fin d) Unit ℂ} {ν u ρ : I → ℝ} {f : K → ℕ} {h : Two d}

open RootBasis Kpz.ThermalCurrent RootConstruction

/-- An occupied simple lowering above the completely polarized product
state, expressed using the metric of the original Lie generators. -/
structure SimpleMode (V : Rep G (Fin d)) (p F : One d) (κ : ℝ) : Prop where
  positive : 0 < κ
  simple :
    ∃ (t : ℝ) (ht : 0 < t) (r : ℕ) (J K : Type) (_ : Fintype J) (_ : Fintype K)
      (R : RootBasis (Rescale.representation V ht.ne') (Fin r) J) (ρ : Fin r → ℝ)
      (D : SimpleRoots R K) (x : Matrix (Fin d) Unit ℂ) (f : K → ℕ)
      (H : D.HighestWeight f (x*xᴴ)) (i : K),
      RootFrame R ρ ∧ R.HighestColumn H.ν x ∧ 0 < f i ∧ p = vacuum x ∧
        F = R.F (D.α i) ∧ κ = t^2 / R.values H.ν (D.α i)

/-- No particular simple Lie type is required. -/
theorem simple_mode [NeZero N] [NeZero d] (hV : 0 < V.cT) :
    ∃ (p F : One d) (κ : ℝ), SimpleMode V p F κ := by
  obtain ⟨t,ht,r,J,K,_,_,R,ρ,D,x,f,H,fr,_,hx,hf,_⟩ := normalized_weights hV
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
  have hp : 0 < f i := Nat.pos_of_ne_zero hi
  have hk : 0 < R.values H.ν (D.α i) := by
    rw [H.coefficients,D.simple_value]
    exact mul_pos (Nat.cast_pos.mpr hp) (D.scale_pos _)
  exact ⟨vacuum x,R.F (D.α i),t^2 / R.values H.ν (D.α i),
    div_pos (sq_pos_of_pos ht) hk,t,ht,r,J,K,inferInstance,inferInstance,R,ρ,D,x,f,H,i,fr,
      hx,hp,rfl,rfl,rfl⟩

variable {p F : One d} {κ σ : ℝ}

theorem SimpleMode.hopping (M : SimpleMode V p F κ)
    (hi : Invariant V h) (hh : hᴴ = h) (ht : ∀ a, Test V h σ (V.T a)) :
    Hopping h p F (σ * κ / 2) := by
  obtain ⟨t,hp,r,J,K,_,_,R,ρ,D,x,f,H,i,fr,hx,hf,rfl,rfl,rfl⟩ := M.simple
  have hk : 0 < R.values H.ν (D.α i) := by
    rw [H.coefficients,D.simple_value]
    exact mul_pos (Nat.cast_pos.mpr hf) (D.scale_pos _)
  rw [show σ * (t^2 / R.values H.ν (D.α i)) / 2 =
      t^2 * σ / (2 * R.values H.ν (D.α i)) by ring]
  apply simple_hopping hx fr D i hk (Rescale.invariant hp.ne' hi) hh
  intro a
  rw [Rescale.spin]
  exact (Rescale.test hp.ne' (ht a)).smul _

theorem SimpleMode.bond [NeZero d] (M : SimpleMode V p F κ) (Q : RationalSquare V) :
    Hopping Q.h8 p F κ := by
  have ht (a : Fin N) : Test V Q.h8 2 (V.T a) := by
    simpa only [V.act_single] using Q.test (Pi.single a 1)
  simpa only [mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
    using M.hopping Q.invariant Q.herm ht

end Kpz.Yangian.Magnon
