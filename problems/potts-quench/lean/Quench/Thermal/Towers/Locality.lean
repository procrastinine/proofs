module

public import Quench.Thermal.Towers.Angular

/-!
# Exclusion and exact weights from spacelike locality

The Fourier series for the imaginary part is tested against products
of smooth real functions supported strictly inside the centered
square. The cutoff includes all pairs whose two levels sum to at
most n. No information at the sides of the square is assumed.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

def cut (ν F : Matrix) (n : ℕ) := ∑ p ∈ triangle n, term ν F p

/-- Distributional reality on the open spacelike square, tested on
smooth products. The two half-waves at frequencies i+l and j+l
have opposite signs in the exponential. -/
def Locality (o : Offsets) (ν μ : Matrix) :=
  ∀ f g : ℝ → ℝ, Interior f → Interior g →
    Tendsto (fun n => cut ν (commutator o.α f g) n + cut μ (commutator o.β f g) n)
      atTop (𝓝 0)

theorem triangle_limit : Tendsto triangle atTop atTop := by
  refine tendsto_atTop.mpr fun s => ?_
  change ∀ᶠ n in atTop, ∀ p ∈ s, p ∈ triangle n
  rw [Finset.eventually_all]
  exact fun p _ => (eventually_ge_atTop (p.1+p.2)).mono fun n hn => (mem_triangle _ _).mpr hn

variable {o : Offsets} {ν μ F : Matrix} {v u : ℝ}

theorem FiniteTest.cut_limit (h : FiniteTest ν F) :
    Tendsto (cut ν F) atTop (𝓝 (total ν F)) := by
  have hh : Tendsto (fun s : Finset (ℕ × ℕ) => ∑ p ∈ s, term ν F p) atTop (𝓝 (total ν F)) :=
    h.summable.hasSum
  exact hh.comp triangle_limit

theorem Locality.harmonics (h : Locality o ν μ) (hs : Samples o ν μ v) :
    Harmonics o ν μ := by
  refine hs.harmonics fun n m a b => ?_
  have hu := h _ _ (sineTest_interior n a) (cosineTest_interior m b)
  rw [commutator_eq,commutator_eq] at hu
  have ha : o.Valid v (shiftedWave n a) := ⟨_,by positivity,shifted_decay o hs.lt.le n a⟩
  have hb : o.Valid v (shiftedWave m b) := ⟨_,by positivity,shifted_decay o hs.lt.le m b⟩
  have h1 := (hs.lower.test hs.low (ha.read o.low (-1)) (hb.read o.low 1)).cut_limit
  have h2 := (hs.upper.test hs.high (ha.read o.high (-1)) (hb.read o.high 1)).cut_limit
  exact tendsto_nhds_unique (h1.add h2) hu

theorem Locality.compatible (h : Locality o ν μ) (hs : Samples o ν μ v) :
    Compatible o (o.weight ν) (o.weight μ) :=
  hs.compatible (h.harmonics hs)

/-- The count is on the sum of the two families and can have
any exponent strictly below both 2(2β−1) and α+β. -/
theorem locality_rigidity (hν : Positive ν) (hμ : Positive μ)
    (hu : u < min (2*o.p) o.B) (hg : Growth (fun i j => ν i j + μ i j) u)
    (h : Locality o ν μ) : ProductLaw o ν μ := by
  have h₁ : Growth ν u := hg.mono fun i j => le_add_of_nonneg_right (hμ.nonneg _ _)
  have h₂ : Growth μ u := hg.mono fun i j => le_add_of_nonneg_left (hν.nonneg _ _)
  obtain ⟨_,hs,hv⟩ := Samples.of_growth hν hμ hu h₁ h₂
  exact weighted_rigidity hν hμ hv hs.lowerSum hs.upperSum (h.compatible hs)

/-- A single dimensionless exponent bound suffices for the two
magnetic offsets of the three-state problem. -/
def magnetic : Offsets :=
  ⟨1/15,2/3,by norm_num,by norm_num,by norm_num⟩

theorem magnetic_rigidity (hν : Positive ν) (hμ : Positive μ)
    (hu : u < 2/3) (hg : Growth (fun i j => ν i j + μ i j) u)
    (h : Locality magnetic ν μ) : ProductLaw magnetic ν μ := by
  refine locality_rigidity hν hμ ?_ hg h
  norm_num [magnetic,Offsets.p,Offsets.B]
  exact hu

end Quench.Tower
end
