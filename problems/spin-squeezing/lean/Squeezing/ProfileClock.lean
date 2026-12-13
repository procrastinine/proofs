module

public import Squeezing.ProfileQuench
public import Squeezing.Correspondence

@[expose] public section

/-!
# Which axial energies squeeze within a given time?

If the errors in the one-spin energies accumulate on the scale of
at most a linear time, scalable squeezing occurs precisely when the
quadratic shear can grow without bound.
-/

noncomputable section
namespace Squeezing
open ChainOperators Conjecture Exchange GuardHilbert Axial Filter
open scoped Topology

structure ProfileFamily (f : Family) where
  K : (k : ℕ) → Op (f.sites k)
  F : ℕ → ℝ → ℝ
  b : ℕ → ℝ
  D : ℕ → ℝ
  invariant : ∀ k, Rotational (K k)
  regular : ∀ᶠ k in atTop, RegularProfile (f.sites k) (F k) (b k) (D k)
  hamiltonian : ∀ k, f.H k = K k + profile (f.sites k) (F k)

namespace ProfileFamily
variable {f : Family} {T : ℕ → ℝ} {R : ℝ}

theorem necessary (d : ProfileFamily f) (hR : 0 ≤ R)
    (hT : ∀ᶠ k in atTop, d.D k * T k ≤ R * f.sites k)
    (h : gainWithin f T) : Tendsto (fun k => d.b k * T k) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  let G := max B 1
  have hp : 0 < G := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε := 1/(2*(1+24*(3+R+G)^2))
  have he : 0 < ε := by unfold ε; positivity
  have hn : Tendsto (fun k => (f.sites k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp f.growing
  filter_upwards [h ε he,d.regular,hT,hn.eventually (eventually_ge_atTop (G^3)),
    f.growing.eventually (eventually_gt_atTop 0)] with k hk hr ht hs hN
  obtain ⟨t,⟨h0,h1⟩,hw⟩ := hk
  by_contra! hc
  have hpos := mul_nonneg hr.nonneg h0
  have hg : d.b k*t ≤ G := (mul_le_mul_of_nonneg_left h1 hr.nonneg).trans
    (hc.le.trans (le_max_left B 1))
  have h3 := (pow_le_pow_left₀ hpos hg 3).trans hs
  rw [d.hamiltonian] at hw
  have hh := hr.necessary hN (d.invariant k) h0 hR
    ((mul_le_mul_of_nonneg_left h1 hr.bound).trans ht) rfl h3 hw
  have hh' : (3+R+d.b k*t)^2 ≤ (3+R+G)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hg]) 2
  have he' : ε*(1+24*(3+R+G)^2)=1/2 := by unfold ε; field_simp
  linarith only [hh,he',mul_le_mul_of_nonneg_left hh' he.le]

theorem sufficient (d : ProfileFamily f) (hR : 0 ≤ R)
    (hT : ∀ᶠ k in atTop, d.D k * T k ≤ R * f.sites k)
    (h : Tendsto (fun k => d.b k * T k) atTop atTop) :
    polarizedGainWithin f T := by
  intro ε he
  let G := Real.sqrt (96*(3+R)^2/ε)
  have hg : 0 < G := by unfold G; positivity
  have hq : 96*(3+R)^2 ≤ ε*(1+G^2) := by
    unfold G
    rw [Real.sq_sqrt (by positivity),mul_add,mul_div_cancel₀ _ he.ne']
    linarith
  have hn : Tendsto (fun k => (f.sites k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp f.growing
  filter_upwards [d.regular,hT,hn.eventually (eventually_ge_atTop (G^3)),
    f.growing.eventually (eventually_gt_atTop 0),h.eventually (eventually_ge_atTop G),
    hn.eventually (eventually_ge_atTop (6*(R+2*G)^2)),
    hn.eventually (eventually_ge_atTop (6*(R+2*G)^2/ε))]
    with k hr ht hc hN hG hsize hlarge
  have hb : 0 < d.b k := by
    by_contra! hh
    have hz := le_antisymm hh hr.nonneg
    change G ≤ d.b k * T k at hG
    rw [hz,zero_mul] at hG
    exact hg.not_ge hG
  let t := G/d.b k
  have h0 : 0 ≤ t := by unfold t; positivity
  have h1 : t ≤ T k := (div_le_iff₀ hb).2 (by rw [mul_comm]; exact hG)
  have hT' := (mul_le_mul_of_nonneg_left h1 hr.bound).trans ht
  have hg' : d.b k*t = G := mul_div_cancel₀ _ hb.ne'
  have hw := hr.readout hN (d.invariant k) h0 hR hT' hg' hc hsize hq
  rw [d.hamiltonian]
  refine ⟨t,⟨h0,h1⟩,hw.1,?_⟩
  intro s hs
  apply le_trans _ (pow_le_pow_left₀ (by linarith only [hsize]) (hw.2 s hs) 2)
  have hs' := (div_le_iff₀ he).1 hlarge
  linarith only [mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α:=ℝ) (f.sites k)),
    sq_nonneg ((R+2*G)^2)]

theorem gain_iff (d : ProfileFamily f) (hR : 0 ≤ R)
    (hT : ∀ᶠ k in atTop, d.D k * T k ≤ R * f.sites k) :
    gainWithin f T ↔ Tendsto (fun k => d.b k * T k) atTop atTop :=
  ⟨d.necessary hR hT,fun h => (d.sufficient hR hT h).gain⟩

theorem polarized_iff (d : ProfileFamily f) (hR : 0 ≤ R)
    (hT : ∀ᶠ k in atTop, d.D k * T k ≤ R * f.sites k) :
    polarizedGainWithin f T ↔ Tendsto (fun k => d.b k * T k) atTop atTop :=
  ⟨fun h => d.necessary hR hT h.gain,d.sufficient hR hT⟩

end ProfileFamily
end Squeezing
