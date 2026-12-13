module

public import Squeezing.GraphEnergyGaussianBalancePacketFlow

@[expose] public section

/-!
# The exact angular average of the canonical preparation

The phase measurement uses the sum of the ladder identifications.
Its square has identity on every diagonal charge block. Sandwiching
it between Gibbs amplitudes gives a positive density with exactly the
original diagonal blocks, including all spin-length coherences.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open GibbsSymmetry RotationSpectrum.Radius
open Finset
open GraphSpin (P P_commute P_idem P_hermitian P_mul casimir_P spin)
namespace Packet

variable {N j k l : ℕ}

variable {T A X Y B : Op N} {w : Magnet N} {β a z : ℝ}


theorem C_mul (h : j ≠ k) : C N j * C N k = 0 := by
  let f := (system 0 0 (0 : Mat N)).frame
  rw [C_slice f rfl,C_slice f rfl]
  apply Velocity.on_basis f.B
  intro i
  rw [mul_apply_eq_comp,slice_level,zero_apply]
  split
  · next he => rw [slice_level,ite_eq_right (fun hx => h (site_injective N (hx.symm.trans he)))]
  exact map_zero _

theorem C_zero (h : N < j) : C N j = 0 := by
  let f := (system 0 0 (0 : Mat N)).frame
  rw [C_slice f rfl]
  apply Velocity.on_basis f.B
  intro i
  obtain ⟨k,hk,he⟩ := spin_lattice f rfl i
  have hne : k ≠ j := by rw [mem_range] at hk; omega
  rw [slice_level,ite_eq_right (fun hx => hne (site_injective N (he.symm.trans hx))),zero_apply]

theorem C_sum (N : ℕ) : ∑ j ∈ range (N+1), C N j = 1 := by
  let f := (system 0 0 (0 : Mat N)).frame
  apply Velocity.on_basis f.B
  intro i
  obtain ⟨k,hk,he⟩ := spin_lattice f rfl i
  simp only [sum_apply,C_slice f rfl,slice_level]
  rw [sum_eq_single_of_mem k hk,ite_eq_left he,one_apply_eq_self]
  intro j _ hj
  rw [ite_eq_right (fun hx => hj (site_injective N (hx.symm.trans he)))]

def twirl (T : Op N) := ∑ j ∈ range (N+1), C N j*T*C N j

theorem twirl_dual (T : Op N) (hc : Commute (jz N) A) :
    basisTrace (twirl T*A) = basisTrace (T*A) := by
  have he (j : ℕ) : basisTrace (C N j*T*C N j*A) = basisTrace (T*A*C N j) := by
    rw [mul_assoc,mul_assoc,cyclic (C N j),(C_commute j hc).eq,
      mul_assoc,mul_assoc,C_idem,mul_assoc]
  rw [twirl,sum_mul,trace_finset]
  simp only [he,←trace_finset,←mul_sum,C_sum,mul_one]

namespace Ladders

variable (s : Ladders N)

def beam := ∑ j ∈ range (N+1), s.U j

def effect := s.beam * star s.beam

def preparedState (T : Op N) := T*s.beam*star (T*s.beam)

theorem output_positive (T : Op N) : 0 ≤ s.preparedState T := gram_nonneg _

theorem beam_image (j : ℕ) : C N j * s.beam = s.U j := by
  rw [beam,mul_sum,sum_eq_single j]
  · exact s.target _
  · intro k _ hk
    rw [←s.target k,←mul_assoc,C_mul hk.symm,zero_mul]
  intro hj
  have ht := s.target j
  rw [C_zero (by have := mt mem_range.mpr hj; omega : N < j),zero_mul] at ht
  rw [ht.symm,mul_zero]

theorem effect_block (j k : ℕ) : C N j*s.effect*C N k = s.U j*star (s.U k) := by
  have he : star s.beam * C N k = star (s.U k) := by
    simpa only [star_mul,C_star] using congrArg star (s.beam_image k)
  rw [effect,←mul_assoc,s.beam_image,mul_assoc,he]

theorem normalized : twirl s.effect = 1 := by
  simp only [twirl,s.effect_block,s.onto,C_sum]

theorem prepared_block (hc : Commute (jz N) T) (j k : ℕ) :
    C N j*s.preparedState T*C N k = (T*s.U j)*star (T*s.U k) := by
  have he (i : ℕ) : C N i*(T*s.beam) = T*s.U i := by
    rw [←mul_assoc,(C_commute i hc).eq,mul_assoc,s.beam_image]
  have hs : star (T*s.beam)*C N k = star (T*s.U k) := by
    simpa only [star_mul,C_star] using congrArg star (he k)
  rw [preparedState,←mul_assoc,he,mul_assoc,hs]

theorem twirl_prepared (hc : Commute (jz N) T) : twirl (s.preparedState T) = T*star T := by
  simp only [twirl,s.prepared_block hc,star_mul,mul_assoc T,←mul_assoc (s.U _),
    s.onto,←mul_sum,←sum_mul,C_sum,one_mul]

theorem thermal_twirl {f : w.Frame} (h : Law f β T) (hq : w.Q = jz N) :
    twirl (s.preparedState T) = base w.H β := by
  have hc := h.commutes
  rw [hq] at hc
  exact (s.twirl_prepared hc).trans h.density

theorem thermal_trace {f : w.Frame} (h : Law f β T) (hq : w.Q = jz N) :
    basisTrace (s.preparedState T) = 1 := by
  have he := twirl_dual (s.preparedState T) (Commute.one_right (jz N))
  rw [mul_one,mul_one,s.thermal_twirl h hq,base_trace w.hH] at he
  exact he.symm

theorem thermal_mean {f : w.Frame} (h : Law f β T) (hq : w.Q = jz N)
    (hc : Commute (jz N) A) : mean (s.preparedState T) A = gibbs w.H A β := by
  rw [←base_mean w.hH,mean,←twirl_dual _ hc,s.thermal_twirl h hq]
  rfl

end Ladders

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
