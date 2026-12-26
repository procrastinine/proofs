import Kpz.Hubbard.FreeInterval

/-!
# Particle-hole transformation for the free interval

The alternating particle-hole transformation exchanges the
chemical and magnetic fields in the Gibbs weight, while changing
the sign of the interaction in the time evolution. The identities
below hold at each length and real time, including at β equal to zero.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian Kpz.Yangian.Corrected
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.Hubbard

open Kpz.ThermalCurrent Kpz.Singlet
variable (U z β : ℝ) {n : ℕ}

/-- The field conjugate to the difference of spin occupations. -/
def magnetic : One 4 := (z:ℂ) • cast weight

theorem exchange_chemical (x : Fin n) :
    exchangeAll n * loc x (chemical z) * (exchangeAll n)ᴴ = loc x (magnetic z) := by
  rw [chemical,magnetic,loc_smul,← smul_turned,exchange_loc,(exchange_table x.val).2.2.1,loc_smul]

theorem exchange_onsite (x : Fin n) :
    exchangeAll n * loc x (onsite U 0) * (exchangeAll n)ᴴ = loc x (onsite (-U) 0) := by
  simp only [onsite,Complex.ofReal_zero,zero_smul,sub_zero,loc_smul,← smul_turned,
    exchange_loc,(exchange_table x.val).2.1,map_neg,loc_neg,smul_neg,Complex.ofReal_neg,
    neg_div,neg_smul]

theorem exchange_energy (n : ℕ) :
    exchangeAll (n+1) * energy U 0 n * (exchangeAll (n+1))ᴴ = energy (-U) 0 n := by
  have he := (exchange_chains U 0).energy (n+1)
  have he' : hubbardField (-U) 0 = hubbard (-U) 0 := by
    unfold hubbardField hubbard
    have h : fieldSite (-U) 0 = onsite (-U) 0 := by simp [fieldSite,onsite]
    congr 1
  rw [he'] at he
  rw [energy_last,energy_last,Matrix.mul_add,Matrix.add_mul,← he,exchange_onsite]

theorem exchange_exponent (n : ℕ) :
    exchangeAll (n+1) * freeExponent U β (chemical z) n * (exchangeAll (n+1))ᴴ =
      freeExponent (-U) β (magnetic z) n := by
  rw [freeExponent,freeExponent,Matrix.mul_sub,Matrix.sub_mul,← smul_turned,exchange_energy,
    Finset.mul_sum,Finset.sum_mul]
  exact congrArg (_-·) (sum_congr rfl fun x _ => exchange_chemical z x)

theorem exchange_left (i : Fin n) :
    exchangeAll n * Yangian.left i (spin 2) * (exchangeAll n)ᴴ = Yangian.left i number := by
  rw [Yangian.left,Yangian.left,Finset.mul_sum,Finset.sum_mul]
  exact sum_congr rfl fun x _ => ((exchange_chains 0 0).density n x).symm

theorem exchange_flow (i : Fin (n+1)) :
    exchangeAll (n+1) * ThermalState.current (energy U 0 n) (Yangian.left i (spin 2)) *
      (exchangeAll (n+1))ᴴ =
    ThermalState.current (energy (-U) 0 n) (Yangian.left i number) := by
  rw [ThermalState.current,ThermalState.current,spinDeriv,spinDeriv,Matrix.mul_neg,Matrix.neg_mul,
    ← smul_turned,Matrix.mul_sub,Matrix.sub_mul,← mul_turned (exchange_unitary _),
    ← mul_turned (exchange_unitary _),exchange_energy,exchange_left]

theorem exchange_dynamic_pair (i j : Fin (n+1)) (t : ℝ) :
    gibbs (freeExponent (-U) β (magnetic z) n) 1
      (loc i number * evo (energy (-U) 0 n) t (loc j number)) =
    gibbs (freeExponent U β (chemical z) n) 1
      (loc i (spin 2) * evo (energy U 0 n) t (loc j (spin 2))) := by
  rw [← exchange_exponent,← exchange_energy,(exchange_chains 0 0).density _ i,
    (exchange_chains 0 0).density _ j,evo_turned (exchange_unitary _) t,
    mul_turned (exchange_unitary _),gibbs_turned (exchange_unitary _)]

theorem exchange_transfer (i : Fin (n+1)) (t : ℝ) :
    Kpz.ThermalTransport.transferVariance (energy (-U) 0 n) (Yangian.left i number) 1 t
      (freeExponent (-U) β (magnetic z) n) =
    Kpz.ThermalTransport.transferVariance (energy U 0 n) (Yangian.left i (spin 2)) 1 t
      (freeExponent U β (chemical z) n) := by
  let D := Yangian.left i (spin 2) - evo (energy U 0 n) t (Yangian.left i (spin 2))
  have h : Yangian.left i number - evo (energy (-U) 0 n) t (Yangian.left i number) =
      exchangeAll _ * D * (exchangeAll _)ᴴ := by
    rw [← exchange_left,← exchange_energy,evo_turned (exchange_unitary _) t]
    unfold D
    rw [Matrix.mul_sub,Matrix.sub_mul]
  simp only [Kpz.ThermalTransport.transferVariance,h]
  rw [← exchange_exponent,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc _ Dᴴ,mul_turned (exchange_unitary _),gibbs_turned (exchange_unitary _)]


end Kpz.Hubbard
