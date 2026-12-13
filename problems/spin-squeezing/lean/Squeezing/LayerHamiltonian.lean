module

public import Squeezing.LayerBlocks
public import Squeezing.AxialProfile

@[expose] public section

/-!
# Two quadratic charge Hamiltonians

The first layer has $N$ spins, charge $Q$, and interaction $K$.
There are $M$ hidden spins with charge $L$. One Hamiltonian twists
the two charges separately. The second couples them through
$Q^2+(Q+2L)^2$. An arbitrary hidden potential diagonal in the spin
basis may be added to both Hamiltonians.
-/

noncomputable section
namespace Squeezing.Layer

open ChainOperators Exchange Axial SpinBath

variable {N M : ℕ}

def charge (y : Config M) := bathCharge y/2

def measured (M : ℕ) (A : Op N) : Op (N+M) := block (fun _ => A)

def hidden (V : Config M → ℝ) : Op (N+M) := block (fun y => (V y:ℂ) • (1:Op N))

def Q (N M : ℕ) := measured M (jz N)
def L (N M : ℕ) := hidden (N:=N) (charge (M:=M))

def good (K : Op N) (M : ℕ) (a b : ℝ) : Op (N+M) :=
  measured M K + ((1/(2*(N:ℝ)):ℝ):ℂ) •
    ((a:ℂ) • (Q N M)^2 + ((6*b-a:ℝ):ℂ) • (L N M)^2)

def bad (K : Op N) (M : ℕ) (b : ℝ) : Op (N+M) :=
  measured M K + ((b/(2*(N:ℝ)):ℝ):ℂ) •
    ((Q N M)^2 + (Q N M + (2:ℂ) • L N M)^2)

def sector (K : Op N) (χ h e : ℝ) :=
  K + profile N (fun m => χ*m^2 + h*m + e)

def goodBlock (K : Op N) (a b : ℝ) (V : Config M → ℝ) (y : Config M) :=
  sector K (a/(2*N)) 0 (((6*b-a)/(2*N))*charge y^2+V y)

def badBlock (K : Op N) (b : ℝ) (V : Config M → ℝ) (y : Config M) :=
  sector K (b/N) (b/N*bathCharge y) ((2*b/N)*charge y^2+V y)

theorem slice_measured (A : Op N) (y : Config M) (v : Space (N+M)) :
    slice N y (measured M A v) = A (slice N y v) := slice_block _ _ _

theorem slice_hidden (V : Config M → ℝ) (y : Config M) (v : Space (N+M)) :
    slice N y (hidden V v) = (V y:ℂ) • slice N y v := slice_block _ _ _

theorem slice_Q (y : Config M) (v : Space (N+M)) :
    slice N y (Q N M v) = jz N (slice N y v) := slice_measured _ _ _

theorem slice_L (y : Config M) (v : Space (N+M)) :
    slice N y (L N M v) = (charge y:ℂ) • slice N y v := slice_hidden _ _ _

theorem z_apply (v : Space N) (x : Config N) :
    jz N v x = ((bathCharge x/2:ℝ):ℂ)*v x := by
  rw [jz,diagonal_apply,ChainPhase.z_sum]
  push_cast
  rfl

theorem good_eq (K : Op N) (a b : ℝ) (V : Config M → ℝ) :
    good K M a b + hidden V = block (goodBlock K a b V) := by
  apply ContinuousLinearMap.ext
  intro v
  apply slice_ext
  intro y
  rw [slice_block]
  simp only [good,pow_two,add_apply,smul_apply,mul_apply_eq_comp,
    map_add,map_smul,slice_measured,slice_Q,slice_L,slice_hidden]
  apply PiLp.ext
  intro x
  simp only [goodBlock,sector,add_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    profile_apply,z_apply]
  push_cast
  ring

theorem bad_eq (K : Op N) (b : ℝ) (V : Config M → ℝ) :
    bad K M b + hidden V = block (badBlock K b V) := by
  apply ContinuousLinearMap.ext
  intro v
  apply slice_ext
  intro y
  rw [slice_block]
  simp only [bad,pow_two,add_apply,smul_apply,mul_apply_eq_comp,
    map_add,map_smul,slice_measured,slice_Q,slice_L,slice_hidden]
  apply PiLp.ext
  intro x
  simp only [badBlock,sector,add_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    profile_apply,z_apply,charge]
  push_cast
  ring

theorem sector_symmetric {K : Op N} (hK : K.toLinearMap.IsSymmetric) (χ h e : ℝ) :
    (sector K χ h e).toLinearMap.IsSymmetric := hK.add (profile_symmetric _ _)

theorem good_symmetric {K : Op N} (hK : K.toLinearMap.IsSymmetric)
    (a b : ℝ) (V : Config M → ℝ) :
    (good K M a b + hidden V).toLinearMap.IsSymmetric := by
  rw [good_eq]
  exact block_symmetric fun _ => sector_symmetric hK _ _ _

theorem bad_symmetric {K : Op N} (hK : K.toLinearMap.IsSymmetric)
    (b : ℝ) (V : Config M → ℝ) :
    (bad K M b + hidden V).toLinearMap.IsSymmetric := by
  rw [bad_eq]
  exact block_symmetric fun _ => sector_symmetric hK _ _ _

theorem sector_eigen {K : Op N} {u : Space N} {E m : ℝ}
    (hK : K u = (E:ℂ) • u) (hQ : jz N u = (m:ℂ) • u) (χ h e : ℝ) :
    sector K χ h e u = ((E + χ*m^2 + h*m + e:ℝ):ℂ) • u := by
  rw [sector,add_apply,hK,profile_eigen _ hQ,←add_smul]
  congr 1
  push_cast
  ring

end Squeezing.Layer
