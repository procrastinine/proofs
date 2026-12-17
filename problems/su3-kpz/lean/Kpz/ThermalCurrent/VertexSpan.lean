import Kpz.ThermalCurrent.VertexStack

/-!
# Physical multiplets with arbitrary register coefficients

An operator is in the multiplet of a family D when the physical
entries are linear combinations of D. No condition is imposed on
the register entries.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.Rows.Finite

variable {γ : Type} [Fintype γ] [DecidableEq γ]

namespace Turn

open scoped MatrixOrder ComplexOrder

variable {R : Gate α d} {c : ℂ} {H : Fin N → Matrix α α ℂ}
    {ε : ℝ} {P : Obs d n} {X : Joint γ d n}

def Multiplet (D : Fin N → Obs d n) (X : Joint α d n) :=
  ∃ B : Fin N → Matrix α α ℂ,
    X = ∑ a, auxHom α _ (B a) * siteHom α _ (D a)

namespace Multiplet

variable {D : Fin N → Obs d n} {Y M : Joint α d n}

theorem zero (α : Type) [Fintype α] [DecidableEq α] (D : Fin N → Obs d n) :
    Multiplet D (0 : Joint α d n) := ⟨fun _ => 0,by simp⟩

theorem add (hy : Multiplet D Y) (hm : Multiplet D M) : Multiplet D (Y + M) := by
  obtain ⟨B,rfl⟩ := hy
  obtain ⟨C,rfl⟩ := hm
  exact ⟨fun a => B a + C a,by simp only [map_add,Matrix.add_mul,Finset.sum_add_distrib]⟩

theorem sub (hy : Multiplet D Y) (hm : Multiplet D M) : Multiplet D (Y - M) := by
  obtain ⟨B,rfl⟩ := hy
  obtain ⟨C,rfl⟩ := hm
  exact ⟨fun a => B a - C a,by simp only [map_sub,Matrix.sub_mul,Finset.sum_sub_distrib]⟩

theorem smul (hy : Multiplet D Y) (z : ℂ) : Multiplet D (z • Y) := by
  obtain ⟨B,rfl⟩ := hy
  exact ⟨fun a => z • B a,by simp only [map_smul,smul_mul_assoc,Finset.smul_sum]⟩

theorem left (hy : Multiplet D Y) (T : Matrix α α ℂ) :
    Multiplet D (auxHom α _ T * Y) := by
  obtain ⟨B,rfl⟩ := hy
  exact ⟨fun a => T * B a,by simp only [map_mul, Finset.mul_sum,Matrix.mul_assoc]⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Joint α d n}
    (hf : ∀ i ∈ s, Multiplet D (f i)) : Multiplet D (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Multiplet D) (fun _ _ hx hy => hx.add hy) (zero α D) hf

theorem site (α : Type) [Fintype α] [DecidableEq α] (D : Fin N → Obs d n) (a : Fin N) :
    Multiplet D (siteHom α _ (D a)) :=
  ⟨fun b => if a = b then 1 else 0,by simp [ite_mul,apply_ite]⟩

theorem span (α : Type) [Fintype α] [DecidableEq α] (D : Fin N → Obs d n) (z : Fin N → ℂ) :
    Multiplet D (siteHom α _ (∑ a, z a • D a)) := by
  simp only [map_sum,map_smul]
  exact sum (fun a _ => (site α D a).smul _)

theorem lift (γ : Type) [Fintype γ] [DecidableEq γ] (hy : Multiplet D Y) :
    Multiplet D (eA2 γ Y) := by
  obtain ⟨B,rfl⟩ := hy
  exact ⟨fun a => auxHom α γ (B a),by simp only [map_sum,map_mul,eA2_aux,eA2_site]⟩

theorem mean (hy : Multiplet D Y) (hp : ∀ a, ntr (P * D a) = 0) :
    contract P Y = 0 := by
  obtain ⟨B,rfl⟩ := hy
  simp only [map_sum,contract_left,contract_site,hp,zero_smul,Matrix.mul_zero,Finset.sum_const_zero]

theorem through_mean (hy : Multiplet D X)
    (hp : ∀ a, contract P (R.Ugᴴ * siteHom α _ (D a) * R.Ug) = 0) :
    contract P (through R X) = 0 := by
  obtain ⟨B,rfl⟩ := hy
  simp only [through_sum,through_tensor,map_sum,contract_left,contract_eA2,hp,map_zero,
    Matrix.mul_zero,Finset.sum_const_zero]

end Multiplet

end Turn
end Kpz.ThermalCurrent
