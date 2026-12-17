import Kpz.ThermalCurrent.VertexRaySquareC

/-!
# Regular rational bonds on the fundamental symplectic sites

The two-coordinate formula produces a rational Yang–Baxter matrix
on the physical square, with normalization at its symmetric top. The
derivative is therefore fixed exactly. The current test characterizes
its affine family among all Hermitian invariant bonds.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


open Kpz.ThermalRegister.Casimir Kpz.Yangian.Columns
open scoped ComplexOrder

variable {N d n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {J : Type} [Fintype J] {U : RootBasis V (Fin n) J}
    {ρ μ η ξ : Fin n → ℝ} {δ : ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ}

namespace SymplecticFrame

variable {i j a b : Fin n} {k l p : J} {y z : Matrix (Fin d) Unit ℂ}
    (D : SymplecticFrame U δ) (H : RootFrame U ρ)
    (hx : U.HighestColumn (fundamental n δ r) x)

include D H hx

theorem regular [NeZero n] [NeZero d] (hr : r ≤ n) :
    ∃ (Q : RationalSquare V) (C : SymplecticSquare Q.S n r),
      C.u Q.root = r ∧ C.v Q.root = 0 ∧ Q.z = C.chart.labels Q.root ∧
      Q.h8 = Q.S.bond (fun j => C.chart.energy j - C.chart.energy Q.root) := by
  have : Nonempty J := ⟨(D.long 0).choose⟩
  obtain ⟨m,T,ν,P,hs,j,ht,hj⟩ := Reduction.square_of_simple H hx (D.simple H hx)
  obtain ⟨C,h₁,h₂⟩ := D.coordinates H hx P hr hs ht hj
  let Q : RationalSquare V := ⟨m,T,j,C.chart.labels j,C.phases j,hj⟩
  exact ⟨Q,C,h₁,h₂,rfl,Reduction.bond_of_chart (Q:=Q) C.matches_spectrum⟩

theorem rational [NeZero n] [NeZero d] (hr : r ≤ n) : Nonempty (RationalSquare V) := by
  obtain ⟨Q,_⟩ := D.regular H hx hr
  exact ⟨Q⟩

end SymplecticFrame
end Kpz.ThermalCurrent
