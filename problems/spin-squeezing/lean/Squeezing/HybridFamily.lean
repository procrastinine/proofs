module

public import Squeezing.HybridWitness

@[expose] public section


/-! # Growing finite spin graphs and the thermodynamic quench statement -/
noncomputable section
namespace Squeezing.HybridFamily
open ChainOperators Conjecture GuardHilbert Filter
open scoped Topology

/-- A subextensive energy error and uniform finite-size witnesses give the
product, energy, time, and squeezing quantifiers of the thermodynamic target. -/
theorem scalable_of_certificates (f : Family) (β K : ℝ) (B : ℕ → ℝ) (hK : 0<K)
    (hB : Tendsto (fun k => B k/(f.sites k:ℝ)) atTop (𝓝 0))
    (cert : ∀ k, ∃ (v : Space (f.sites k)) (t : ℝ), IsProduct v ∧ ‖v‖=1 ∧
      |expval (f.H k) v - gibbs (f.H k) (f.H k) β| ≤ B k ∧ 0≤t ∧
      t ≤ K*Real.sqrt (Real.sqrt (f.sites k:ℝ)) ∧
      squeezeWitness (Protection.schrodinger (f.H k) t v) (384/Real.sqrt (f.sites k:ℝ))) :
    scalableQuench f β := by
  choose ψ t hprod hnorm he ht htime hw using cert
  refine ⟨ψ,t,384,K,1/2,1/4,by norm_num,hK,by norm_num,by norm_num,
    fun k => ⟨hprod k,hnorm k⟩,?_,Eventually.of_forall fun k => ⟨ht k,?_,?_⟩⟩
  · apply (tendsto_zero_iff_abs_tendsto_zero _).2
    refine squeeze_zero (fun k => abs_nonneg _) (fun k => ?_) hB
    change |(expval (f.H k) (ψ k)-gibbs (f.H k) (f.H k) β)/(f.sites k:ℝ)| ≤ _
    rw [abs_div, abs_of_nonneg (show 0 ≤ (f.sites k:ℝ) from Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right (he k) (Nat.cast_nonneg _)
  · have hs : Real.sqrt (Real.sqrt (f.sites k:ℝ)) = (f.sites k:ℝ)^(1/4:ℝ) := by
      rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    simpa only [hs] using! htime k
  · simpa only [Real.sqrt_eq_rpow] using! hw k

/-- The finite graphs may depend on volume. Edge labels enumerate undirected
terms; the exchange weight and endpoints can vary at every volume. -/
structure Graphs where
  n : ℕ → ℕ
  large : ∀ k, 16 ≤ n k + 2
  growing : Tendsto (fun k => n k + 2) atTop atTop
  edges : ℕ → ℕ
  left : (k : ℕ) → Fin (edges k) → Fin (n k+2)
  right : (k : ℕ) → Fin (edges k) → Fin (n k+2)
  weight : (k : ℕ) → Fin (edges k) → ℝ
  positive : ∀ k i, 0≤weight k i

def family (G : Graphs) (κ : ℝ) : Family where
  sites k := G.n k + 2
  growing := G.growing
  H k := HybridQuench.exchange (G.left k) (G.right k) (G.weight k)+HybridQuench.xy (G.n k+2) κ
  hermitian k := HybridCasimir.hybrid_hermitian (G.left k) (G.right k) (G.weight k) κ

theorem charge_invariant (G : Graphs) (κ : ℝ) : chargeInvariant (family G κ) :=
  fun k => HybridCasimir.charge_invariant (G.left k) (G.right k) (G.weight k) κ

/-- Microscopic planar Gibbs order and energy-matched, autonomous scalable
Wineland squeezing on a growing sequence of finite graphs. The maximum weighted
degree may grow, provided its error budget is subextensive. -/
theorem scalable_subextensive (G : Graphs) (κ β : ℝ) (D : ℕ → ℝ)
    (hκ : 0<κ) (hβ : 0<β) (hT : 8*Real.log 2 ≤ β*κ) (hD : ∀ k, 0≤D k)
    (hdegree : ∀ k i, i<G.n k+2 →
      HybridMatch.degree (G.left k) (G.right k) (G.weight k) i ≤ D k)
    (herr : Tendsto (fun k => (D k+κ)/((G.n k+2:ℕ):ℝ)) atTop (𝓝 0)) :
    let f := family G κ
    chargeInvariant f ∧
    (∀ k, (f.sites k:ℝ)^2/8 ≤ gibbs (f.H k) ((jx (f.sites k))^2+(jy (f.sites k))^2) β) ∧
    scalableQuench f β := by
  let f := family G κ
  have finite (k : ℕ) := HybridWitness.microscopic_ordered_quench (G.n k) (G.large k)
    (G.left k) (G.right k) (G.weight k) (G.positive k) κ (D k) β hκ (hD k) hβ (hdegree k) hT
  refine ⟨charge_invariant G κ,fun k => ?_,?_⟩
  · simpa only [family,OAT.particles,Nat.cast_add,Nat.cast_ofNat] using! (finite k).1
  · apply scalable_of_certificates f β (Real.pi/(2*κ)) (fun k => D k+κ) (by positivity) herr
    intro k
    obtain ⟨b,t,hp,hn,he,ht,hmax,_,hw⟩ := (finite k).2
    refine ⟨HybridProduct.ket b,t,hp,hn,he,ht,?_,?_⟩
    · simpa only [f,family,OAT.particles,Nat.cast_add,Nat.cast_ofNat] using! hmax
    · simpa only [f,family,OAT.particles,Nat.cast_add,Nat.cast_ofNat] using! hw

/-- A fixed weighted-degree bound suffices for the thermodynamic quench. -/
theorem scalable (G : Graphs) (κ β D : ℝ) (hκ : 0<κ) (hβ : 0<β)
    (hT : 8*Real.log 2 ≤ β*κ) (hD : 0≤D)
    (hdegree : ∀ k i, i<G.n k+2 →
      HybridMatch.degree (G.left k) (G.right k) (G.weight k) i ≤ D) :
    let f := family G κ
    chargeInvariant f ∧
    (∀ k, (f.sites k:ℝ)^2/8 ≤ gibbs (f.H k) ((jx (f.sites k))^2+(jy (f.sites k))^2) β) ∧
    scalableQuench f β :=
  scalable_subextensive G κ β (fun _ => D) hκ hβ hT (fun _ => hD) hdegree
    ((tendsto_const_div_atTop_nhds_zero_nat (D+κ)).comp G.growing)

end Squeezing.HybridFamily
