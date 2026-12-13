module

public import Squeezing.GraphEnergyTorusSequence
public import Squeezing.GraphDynamicsXXZ

@[expose] public section

/-!
# Microscopic XXZ families on periodic lattices

The profile is a normalized inverse power of the shortest Euclidean
distance. An additional rotationally invariant Hamiltonian may be
present at every volume. Its positive part can have any bounded
coefficient relative to the spin deficit. The negative coefficient
must be less than half the uniform spectral gap.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Torus
open Finset

open ChainOperators GraphDynamics GraphSpin GraphCost GuardHilbert Filter
open scoped Topology

variable {d : ℕ} {n L : ℕ → ℕ} {p J Jz : ℝ} {K : ∀ k, Op (n k+2)}

structure Magnet {n : ℕ → ℕ} (d : ℕ) (p J Jz : ℝ) (K : ∀ k, Op (n k+2)) : Prop where
  size : Tendsto n atTop atTop
  dim : 0 < d
  exponent : 0 ≤ p
  range : p < d
  axial : 0 ≤ Jz
  easy : Jz < J
  exchange : ∃ κ M : ℝ, 0 ≤ κ ∧ 0 ≤ M ∧ 2*κ < J*gap d p ∧
    ∀ᶠ k in atTop, Rotational (K k) ∧
      (∀ v, -κ*expval (loss (n k+2)) v ≤ expval (K k) v) ∧
      (∀ v, expval (K k) v ≤ M*expval (loss (n k+2)) v)

theorem Magnet.zero (hn : Tendsto n atTop atTop) (hd : 0 < d) (hp : 0 ≤ p)
    (h : p < d) (hz : 0 ≤ Jz) (hJ : Jz < J) :
    Magnet (n:=n) d p J Jz (fun k => (0:Op (n k+2))) := by
  have hg := mul_pos (hz.trans_lt hJ) (gap_pos hd h)
  let b : Parameters := ⟨J,J*gap d p,J,0,0,by linarith only [hg],
    mul_lt_of_lt_one_right (hz.trans_lt hJ) (gap_lt d p),hz.trans_lt hJ,le_rfl,le_rfl⟩
  refine ⟨hn,hd,hp,h,hz,hJ,0,0,le_rfl,le_rfl,b.gap,Eventually.of_forall fun k => ?_⟩
  have hh := zero_exchange b (n k+2)
  exact ⟨hh.rotation,hh.lower,hh.upper⟩

theorem Magnet.network {Edge : ℕ → Type*} [∀ k, Fintype (Edge k)]
    (l r : ∀ k, Edge k → Fin (n k+2)) (w : ∀ k, Edge k → ℝ)
    (hn : Tendsto n atTop atTop) (hd : 0 < d) (hp : 0 ≤ p)
    (h : p < d) (hz : 0 ≤ Jz) (hJ : Jz < J)
    {κ M : ℝ} (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hg : 2*κ < J*gap d p)
    (ha : ∀ᶠ k in atTop, ∀ i, degree (l k) (r k) (fun e => max (-w k e) 0) i ≤ κ)
    (hb : ∀ᶠ k in atTop, ∀ i, degree (l k) (r k) (fun e => max (w k e) 0) i ≤ M) :
    Magnet d p J Jz (fun k => GraphSpin.network (l k) (r k) (w k)) := by
  let b : Parameters := ⟨J,J*gap d p,J,κ,M,hg,
    mul_lt_of_lt_one_right (hz.trans_lt hJ) (gap_lt d p),hz.trans_lt hJ,hκ,hM⟩
  refine ⟨hn,hd,hp,h,hz,hJ,κ,M,hκ,hM,hg,?_⟩
  filter_upwards [ha,hb] with k h₁ h₂
  have hh := exchange_network (p:=b) (j:=w k) h₁ h₂
  exact ⟨hh.rotation,hh.lower,hh.upper⟩

variable [∀ k, NeZero (L k)]

def bonds (e : ∀ k, Fin (n k+2) ≃ Point d (L k)) (p a : ℝ) (k : ℕ) :=
  residual (profile (e k) p) a

def interaction (e : ∀ k, Fin (n k+2) ≃ Point d (L k))
    (p J Jz : ℝ) (K : ∀ k, Op (n k+2)) (k : ℕ) :=
  xxz (K k) J Jz (profile (e k) p)

theorem literal (e : ∀ k, Fin (n k+2) ≃ Point d (L k)) (p J Jz : ℝ)
    (K : ∀ k, Op (n k+2)) :
    (fun k => quench (family K J (J-Jz) (bonds e p J) (bonds e p Jz) k)) =
      (fun k => quench (interaction e p J Jz K k)) := by
  funext k t
  exact quench_xxz _ _ _ _ _

theorem Magnet.graphs (h : Magnet d p J Jz K) (e : ∀ k, Fin (n k+2) ≃ Point d (L k)) :
    ∃ b : Parameters, b.J = J ∧ Graphs b K (bonds e p J) (bonds e p Jz) := by
  obtain ⟨κ,M,hκ,hM,hg,hk⟩ := h.exchange
  have hJ := h.axial.trans_lt h.easy
  let b : Parameters := ⟨J,J*gap d p,J,κ,M,hg,
    mul_lt_of_lt_one_right hJ (gap_lt d p),hJ,hκ,hM⟩
  refine ⟨b,rfl,h.size,?_⟩
  filter_upwards [hk] with k hk'
  have hs := side_two (e k)
  exact ⟨by omega,⟨hk'.1,hk'.2.1,hk'.2.2⟩,
    upper (e k) h.dim hs h.exponent h.range hJ.le le_rfl,
    upper (e k) h.dim hs h.exponent h.range h.axial h.easy.le,
    bounded (e k) h.dim hs h.exponent h.range hJ.le le_rfl,
    bounded (e k) h.dim hs h.exponent h.range h.axial h.easy.le⟩

theorem Magnet.protocol (h : Magnet d p J Jz K) (e : ∀ k, Fin (n k+2) ≃ Point d (L k))
    (hp : p < 3*d/4) :
    ∃ c : ℝ, 0 < c ∧ Family (n:=n) (fun k => quench (interaction e p J Jz K k))
      (J-Jz) (fun k => c*strengths e p J Jz k) := by
  obtain ⟨b,hb,hg⟩ := h.graphs e
  have ha := sub_pos.mpr h.easy
  have hs := small e h.size h.dim h.exponent hp h.axial h.easy.le
  have he := hg.protocol ha.ne' hs
  rw [hb,literal] at he
  refine ⟨4*b.coefficient/|J-Jz|,div_pos (mul_pos (by norm_num) b.coefficient_pos)
    (abs_pos.mpr ha.ne'),?_⟩
  convert he using 1
  funext k
  change 4*b.coefficient/|J-Jz| * strengths e p J Jz k =
    4*(b.coefficient * strengths e p J Jz k)/|J-Jz|
  ring

end Squeezing.GraphEnergy.Torus
