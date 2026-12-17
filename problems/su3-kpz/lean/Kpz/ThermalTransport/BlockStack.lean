import Kpz.ThermalFlow.FreeExterior
import Kpz.ThermalTransport.NearLag
import Kpz.ThermalTransport.BandSplit

/-!
# A quantitative estimate for a finite stack

The radius of the near band only depends on the support of the test
and on the maximum block width. In particular it does not grow with
the range of the transmitted current.
-/

noncomputable section
open Matrix Finset Real Filter Kpz.Setting Kpz.Rows Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.GibbsLimit
open Auxiliary Renewal

variable {d n m s p e k H J c : ℕ} [NeZero d] {η : Bond d}
    {β C D θ b z z' δ : ℝ}
    {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {R : Gate α d}
    {q : One d}
    {X : Obs d n} (g : GibbsLimit η β)

def nearRadius (J k : ℕ) := 2*J+k+1

def nearLength (J k : ℕ) := 2*nearRadius J k+k+1

def stackCost (q : One d) (k J H m s : ℕ) (C D : ℝ) (e : ℕ) (θ b δ B : ℝ) :=
  g.nearCost q k (nearLength J k) (min H (nearRadius J k)) C θ b δ (m*B) +
    (2*(H:ℝ)+1)*g.farCost q m k s D e δ

theorem stack_pair (S : Scale (Z η β)) (T : Train η R)
    (hsym : CurrentSymmetry η q R)
    (ha : InsideBound η β q R s C θ p) (hd : Exterior η β q R s D e)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hθ : 0 ≤ θ) (hk : 3 ≤ k) (hkm : k ≤ m)
    (hs : C * ((1+k+k+k:ℕ):ℝ)^p * sqrt (nearLength J k+1) ≤ s)
    (hs' : D * ((1+k+m:ℕ):ℝ)^e ≤ s) (hb : (m:ℝ)*T.B ≤ b)
    (hz : 1 < z) (hz' : 1 < z') (hδ : 0 ≤ δ)
    (ht : ∑ js ∈ pieces (nearLength J k+1),
      (law η β S).conditioned (nearLength J k+1) js * lengthCost z js ≤ z^k*δ^2)
    (ht' : ∀ l r, ∑ u ∈ fitting l r, chance (law η β S) l r u * z'^Mark.width u ≤ z'^k * δ^2)
    (hx : Within X (c-2*J) (c+2*J+1)) (hl : H+nearLength J k+2 ≤ c)
    (hr' : c+(H+nearLength J k+2) ≤ n) (x : ℝ) :
    ‖gibbs (η.HZ 0 n) β (Xᴴ * (R.pow m).TcU (bandAt (g.testBond q) x H c n))‖ ≤
      freeNorm η β X * g.stackCost q k J H m s C D e θ b δ T.B := by
  unfold stackCost
  refine band_split (min_le_left H (nearRadius J k)) (g.farCost_nonneg _ _ _ _ hD _ hδ) ?_ ?_
  · let a := nearRadius J k
    let l := c-a
    have hh : nearLength J k = 2*a+k+1 := rfl
    have ha' : a = 2*J+k+1 := rfl
    have h₁ : l+(n-l-2)+2 = n := by unfold l; omega
    have hu := g.near_lag S T hsym ha hC hθ hk hkm hs hb hz hz' hδ ht (ht' l (n-l-2))
      h₁ (by unfold l; omega) hx (by unfold l; omega) (by omega) (min_le_right H a)
      (by omega) (by unfold l; omega) x
    rw [show l+a=c by unfold l; omega] at hu
    exact hu
  · intro y hy hy'
    simp only [lagInterval,mem_Icc] at hy hy'
    let l := ((c:ℤ)+y).toNat
    have hh : nearLength J k = 2*(2*J+k+1)+k+1 := rfl
    have hh' : nearRadius J k = 2*J+k+1 := rfl
    have h₁ : l+(n-l-2)+2 = n := by unfold l; omega
    exact g.exterior_pair S hsym hd hD (by omega) hs' h₁ hx (by omega)
      (by omega) hz' hδ ht'

theorem stack_estimate (S : Scale (Z η β)) (T : Train η R)
    (hsym : CurrentSymmetry η q R)
    (ha : InsideBound η β q R s C θ p) (hd : Exterior η β q R s D e)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hθ : 0 ≤ θ) (hk : 3 ≤ k) (hkm : k ≤ m)
    (hs : C * ((1+k+k+k:ℕ):ℝ)^p * sqrt (nearLength J k+1) ≤ s)
    (hs' : D * ((1+k+m:ℕ):ℝ)^e ≤ s) (hb : (m:ℝ)*T.B ≤ b)
    (hz : 1 < z) (hz' : 1 < z') (hδ : 0 ≤ δ)
    (ht : ∑ js ∈ pieces (nearLength J k+1),
      (law η β S).conditioned (nearLength J k+1) js * lengthCost z js ≤ z^k*δ^2)
    (ht' : ∀ l r, ∑ u ∈ fitting l r, chance (law η β S) l r u * z'^Mark.width u ≤ z'^k * δ^2)
    (H : ℕ) {y : Loc d} (hy : Supported y J) (x : ℝ) :
    PhysicalCut.StackEstimate g q R y x J H m
      (g.stackCost q k J H m s C D e θ b δ T.B) 0 := by
  filter_upwards [eventually_ge_atTop (H+nearLength J k+2)] with j hj
  have hw : Supported (testWave y x J) (2*J) := by
    rw [two_mul]
    exact testWave_supported hy x J
  have hh : nearLength J k = 2*(2*J+k+1)+k+1 := rfl
  have hx := (within_box hw (by omega : 2*J ≤ j+1)).center (chainH η j) β
  have hu := g.stack_pair S T hsym ha hd hC hD hθ hk hkm hs hs' hb hz hz' hδ ht ht'
    hx (by omega : H+nearLength J k+2 ≤ j+1) (by unfold edges; omega) x
  rw [chainH,freeNorm_center,← covariance_center,mul_comm] at hu
  dsimp only
  rw [mul_zero,add_zero,band]
  unfold bandAt at hu
  rw [Nat.cast_add,Nat.cast_one] at hu
  exact hu

end Kpz.ThermalTransport.GibbsLimit
