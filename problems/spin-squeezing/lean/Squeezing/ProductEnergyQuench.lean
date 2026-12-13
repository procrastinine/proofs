module

public import Squeezing.ProductEnergyProduct

@[expose] public section

/-!
# Quenching a polarized product with a charge-preserving perturbation

Only the perturbation and its two charged torques require reference
moments. The logarithmic comparison and the change from the rotated
preparation to the actual product are consequences of the ordered
stationary point equation. The resulting estimate is uniform in time.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open ChainOperators HybridCasimir HybridGibbs Conjecture Mixed Ward
open GraphEnergy.MeanField Layer.Thermal Velocity GibbsSymmetry GraphCost TowerIdentity

variable {N : ℕ} {β J a m c l M r W : ℝ} {T : Op N}

def quenchBound (β J a m c l M r W : ℝ) :=
  torqueBound β l M (productBound (β*J/2) (β*a/2) m c) r W

theorem product_spin (hN : 0 < N) (ho : Ordered (β*J/2) m) (hv : 0 < β*a/2)
    (hc : 0 < c) (hg : Drop (β*J/2) m c)
    (hT : T.toLinearMap.IsSymmetric) (ht : Commute T (jz N)) (hβ : 0 ≤ β) (hl : β < l)
    (hm : Exponential (Pointer.base (reference N J a) β) T l M) (hr : 0 < r)
    (hp : Exponential (Pointer.base (reference N J a) β) (comm T (raising N)) r W)
    (hd : Exponential (Pointer.base (reference N J a) β) (comm T (lowering N)) r W) (t : ℝ) :
    rms (state N (2*m) 0)
        (translate (reference N J a+T) (jx N) t - translate (ideal N a) (jx N) t) ≤
      quenchBound β J a m c l M r W * |t| ∧
    rms (state N (2*m) 0)
        (translate (reference N J a+T) (jy N) t - translate (ideal N a) (jy N) t) ≤
      quenchBound β J a m c l M r W * |t| := by
  obtain ⟨R,⟨d⟩,h₀⟩ := product_log hN ho hv hc hg
  have he := rotational N J
  rw [←ho.stationary]
  exact d.spin (a:=a) (probe_agree N _) (product_frame N _).positive
    he.symmetric hT he.x he.y he.z ht hβ hl hm h₀ hr hp hd t

theorem uniform_product (ho : Ordered (β*J/2) m) (hv : 0 < β*a/2)
    (hβ : 0 ≤ β) (hl : β < l) (hr : 0 < r) (M W : ℝ) :
    ∃ C : ℝ, ∀ {n : ℕ}, 0 < n → ∀ T : Op n, T.toLinearMap.IsSymmetric → Commute T (jz n) →
      Exponential (Pointer.base (reference n J a) β) T l M →
      Exponential (Pointer.base (reference n J a) β) (comm T (raising n)) r W →
      Exponential (Pointer.base (reference n J a) β) (comm T (lowering n)) r W →
      ∀ t : ℝ,
        rms (state n (2*m) 0)
            (translate (reference n J a+T) (jx n) t - translate (ideal n a) (jx n) t) ≤
          C * |t| ∧
        rms (state n (2*m) 0)
            (translate (reference n J a+T) (jy n) t - translate (ideal n a) (jy n) t) ≤
          C * |t| := by
  obtain ⟨c,hc,hg⟩ := pressure_drop ho
  refine ⟨quenchBound β J a m c l M r W,?_⟩
  intro n hn T hT ht hm hp hd
  exact product_spin hn ho hv hc hg hT ht hβ hl hm hr hp hd

end Squeezing.ProductEnergy
