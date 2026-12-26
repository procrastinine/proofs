import Kpz.ThermalCorrected.WavePair

/-!
# The pair of the current with the transported spin

The average of the current wave with the transported spin is a stationary
response: a marked group of cells around the current, a string of
connected groups, and a source.
-/

noncomputable section

open Finset Kpz.ThermalState.Block

namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian Rotation
open Kpz.Yangian.Corrected.Window Kpz.Yangian.Corrected.CellWord
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
open Kpz.ThermalState.Block Renewal
open Kpz.ThermalTransport.Weighted (symPair)
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n i j a c e s m w N δ : ℕ} [NeZero d] {J C g T κ γ ε : ℝ} {S : Cartesian (One d)}
  {η : Bond d} {β k : ℝ} {Θ : Scale (Block.Z η β)} {W : ∀ n, Steps (Joint (SymIdx 2 s) d n)}
  {H₀ G : Joint (SymIdx 2 s) d n} {t : ℂ} {M : Obs d 2}

/-- Amplitude of a marked group. -/
def markAmplitude (Θ : Scale (Block.Z η β)) (W : ∀ n, Steps (Joint (SymIdx 2 s) d n)) (e : ℕ)
    (M : Obs d 2) (x : Margin m) : ℂ :=
  (((law η β Θ).survival m*Margin.mass (law η β Θ) x : ℝ) : ℂ) * meanMark η β W e M x

/-- Distance from the current to the end of its group. -/
def markLag (x : Margin m) : ℤ := (Margin.size x:ℤ) - Margin.site x - 1

/-- The source at distance e+k. -/
def driveLag (Θ : Scale (Block.Z η β)) (W : ∀ n, Steps (Joint (SymIdx 2 s) d n))
    (S : Cartesian (One d)) (e m δ k : ℕ) : ℂ := drive Θ W S e m δ (e+k)

/-- The response of the current wave to a transported spin. -/
def wavePair (Θ : Scale (Block.Z η β)) (W : ∀ n, Steps (Joint (SymIdx 2 s) d n))
    (S : Cartesian (One d)) (e m δ : ℕ) (M : Obs d 2) (k : ℝ) (N : ℕ) : ℂ :=
  FiniteRow.Renewal.stationary (amplitudes (markAmplitude (m:=m) Θ W e M) (driveLag Θ W S e m δ))
    (delays markLag (FiniteRow.Renewal.lag e)) (flow Θ W e m) Cluster.size k N

namespace Sweeps
variable (H : Sweeps W S e (J/s)) (hJ : 0 ≤ J) (hc : ∀ i, η.Conserves (S i))
include H hc

lemma bulkSum_kernel (hs : 0 < s) (hm : e ≤ m+1) (he : e ≤ δ) (E : ℤ) :
    bulkSum Θ W S e m δ M (E+1) = kernel (markAmplitude (m:=m) Θ W e M) markLag
      (driveLag Θ W S e m δ) (flow Θ W e m) Cluster.size (Cluster.upTo m) e E := by
  rw [bulkSum,kernel]
  refine tsum_congr fun x => congrArg (markAmplitude (m:=m) Θ W e M x * ·) ?_
  have hE : E+1+Margin.site x-Margin.size x = E - markLag x := by rw [markLag]; ring
  rw [hE,replyAt,tail]
  split
  · next h =>
    rw [H.reply_series hc hs hm he (by omega)]
    refine sum_congr rfl fun l hl => congrArg (_ * ·) ?_
    have hl' := (Cluster.lengths m).mem_strings.mp hl
    rw [driveLag]
    congr 1
    omega
  · rfl

include hJ in
/-- The pair of the current wave with the wave of transported spins. -/
theorem wave_pair (R : Cluster.Rates (law η β Θ) m) (hR : R.Scales w e s) (hq : 2*(J/s) ≤ R.q)
    (he₀ : 0 < e) (hm : e ≤ m+1) (E : EndState S Θ H₀ G t κ T g) (hn : n ≤ 8*s^16)
    (hM : Mᴴ = M) (hc₀ : s^4 ≤ c) (hN : c+1+N+s ≤ n) (hN' : N ≤ s^16) (hN₀ : 0 < N) (hC₀ : 0 ≤ C)
    (hC : ∀ x : Margin m, ‖meanMark η β W e M x‖ ≤ Margin.envelope R x * C)
    (hJ₀ : ∀ i, ∀ z ≤ i, i+2 ≤ n →
      ntr (Renewal.free η β Θ n z (n-z) * padL d 0 n i 2 M) = 0)
    (hs : Summable fun z => ‖amplitudes (amplitudes (markAmplitude (m:=m) Θ W e M)
      (driveLag Θ W S e m s)) (Renewal.weight (flow Θ W e m)) z‖) (k : ℝ) :
    ‖symPair H₀ β (plane k N fun x => siteHom _ _ (padL d 0 n (c+x) 2 M))
        (plane k N fun y => spinCut (W n) S e (c+1+y)) / N - wavePair Θ W S e m s M k N‖ ≤
      T*(g*R.rowCost e ‖M‖ (probeCost J ‖S 2‖ e) ‖S 2‖ C) +
        (‖M‖*(1+probeCost J ‖S 2‖ e) + R.bulkSize (probeCost J ‖S 2‖ e) C) := by
  have hw := hR.wide
  have h₄ := hR.low
  have hA (x : ℕ) (hx : c+x+2 ≤ n) :
      (siteHom (SymIdx 2 s) (Cfg d n) (padL d 0 n (c+x) 2 M))ᴴ =
        siteHom (SymIdx 2 s) (Cfg d n) (padL d 0 n (c+x) 2 M) := by
    rw [conjTranspose_siteHom,← padL_conjTranspose hx 0 M,hM]
  let A (x : ℕ) := if c+x+2 ≤ n then siteHom (SymIdx 2 s) (Cfg d n) (padL d 0 n (c+x) 2 M) else 0
  have hA' (x : ℕ) : (A x)ᴴ = A x := by
    dsimp only [A]
    split
    · next h => exact hA x h
    · exact conjTranspose_zero
  have hp : plane k N (fun x => siteHom (SymIdx 2 s) (Cfg d n) (padL d 0 n (c+x) 2 M)) =
      plane k N A := sum_congr rfl fun x hx => by
    have hx' := mem_range.mp hx
    dsimp only [A]
    rw [ite_eq_left (by omega)]
  rw [hp,wave_pairs hA']
  rw [wavePair]
  refine stationary_close (N:=N) (Cluster.lengths m) hs k hN₀
    (G:=fun x y => symMean H₀ β (A x) (spinCut (W n) S e (c+1+y))) (fun x hx => ?_)
  have h := H.current_row (Θ:=Θ) hJ hc R hR hq he₀ hm E (i:=c+x) (by omega) hn (a:=c+1)
    (by omega) hN hN' (by omega) hC₀ hC (fun z hz => hJ₀ (c+x) z hz (by omega))
  have hxA : A x = siteHom (SymIdx 2 s) (Cfg d n) (padL d 0 n (c+x) 2 M) := ite_eq_left (by omega)
  have ht (y : ℕ) : ‖symMean H₀ β (A x) (spinCut (W n) S e (c+1+y)) -
        kernel (markAmplitude (m:=m) Θ W e M) markLag (driveLag Θ W S e m s) (flow Θ W e m)
          Cluster.size (Cluster.upTo m) e ((y:ℤ)-x)‖ =
      ‖symMean H₀ β (siteHom _ _ (padL d 0 n (c+x) 2 M))
        (seen (W n) (c+1+y) (measuredAt (W n) S (c+1+y) e) 0 2) -
          bulkSum Θ W S e m s M (((c+1+y:ℕ):ℤ)-((c+x:ℕ):ℤ))‖ := by
    have hd : ((c+1+y:ℕ):ℤ)-((c+x:ℕ):ℤ) = (y:ℤ)-x+1 := by push_cast; ring
    rw [← H.bulkSum_kernel hc (by omega) hm (by omega),hxA,hd,spinCut]
  exact (sum_congr rfl fun y _ => ht y).trans_le h

end Sweeps

end Kpz.ThermalTransport.FiniteRow.SpinMoment
