module

public import Squeezing.MixedWitness
public import Squeezing.GibbsContinuity
public import Squeezing.MixedNoiseGaussian

@[expose] public section

/-!
# Optimizing the readout perpendicular to a moving mean spin

Both the signal and the detector may point in any spatial direction.
At a nonzero mean spin the infimum over physical axes is attained.
Compactness of the unit sphere controls the minimizing directions
when the state changes.
-/

noncomputable section
namespace Squeezing.Homogeneous.Direction

open ChainOperators Conjecture Mixed Filter
open scoped Topology

abbrev Vector := ℝ × ℝ × ℝ

def pairing (v w : Vector) := v.1*w.1 + v.2.1*w.2.1 + v.2.2*w.2.2

def square (v : Vector) := pairing v v

def sphere := {v : Vector | square v = 1}

theorem square_eq (v : Vector) : square v = v.1^2+v.2.1^2+v.2.2^2 := by
  simp only [square,pairing,sq]

theorem pairing_left (a : ℝ) (v w : Vector) :
    pairing (a • v) w = a*pairing v w := by
  simp only [pairing,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem pairing_right (a : ℝ) (v w : Vector) :
    pairing v (a • w) = a*pairing v w := by
  simp only [pairing,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem pairing_sub (u v w : Vector) :
    pairing (u-v) w = pairing u w-pairing v w := by
  simp only [pairing,Prod.fst_sub,Prod.snd_sub]
  ring

theorem pairing_continuous : Continuous (fun p : Vector × Vector => pairing p.1 p.2) := by
  unfold pairing
  fun_prop

theorem square_continuous : Continuous square := by
  unfold square pairing
  fun_prop

theorem compact : IsCompact sphere := by
  apply (isCompact_Icc (a:=((-1,-1,-1):Vector)) (b:=(1,1,1))).of_isClosed_subset
    (isClosed_eq square_continuous continuous_const)
  rintro ⟨x,y,z⟩ hx
  change x*x+y*y+z*z=1 at hx
  change (-1 ≤ x ∧ -1 ≤ y ∧ -1 ≤ z) ∧ (x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1)
  constructor <;> refine ⟨?_,?_,?_⟩ <;>
    nlinarith only [hx,sq_nonneg x,sq_nonneg y,sq_nonneg z,
      sq_nonneg (x-1),sq_nonneg (y-1),sq_nonneg (z-1),
      sq_nonneg (x+1),sq_nonneg (y+1),sq_nonneg (z+1)]

def normalize (v : Vector) := (Real.sqrt (square v))⁻¹ • v

theorem normalized {v : Vector} (h : 0 < square v) : normalize v ∈ sphere := by
  change square (normalize v) = 1
  rw [square,normalize,pairing_left,pairing_right,←mul_assoc,←sq,inv_pow,Real.sq_sqrt h.le]
  exact inv_mul_cancel₀ h.ne'

theorem perpendicular (v : Vector) : ∃ w ∈ sphere, pairing w v = 0 := by
  by_cases h : 0 < v.1^2 + v.2.1^2
  · let u : Vector := (-v.2.1,v.1,0)
    have hu : 0 < square u := by
      simpa only [square_eq,u,neg_sq,zero_pow (by decide : 2 ≠ 0),add_zero,add_comm] using h
    refine ⟨normalize u,normalized hu,?_⟩
    have hh : pairing u v = 0 := by simp only [u,pairing]; ring
    rw [normalize,pairing_left,hh,mul_zero]
  have hx : v.1 = 0 := by nlinarith only [h,sq_nonneg v.2.1]
  exact ⟨(1,0,0),by simp [sphere,square,pairing],by simp [pairing,hx]⟩

variable {N : ℕ} {ρ : Op N} {q : ℝ}

def signal (ρ : Op N) : Vector := (mean ρ (jx N),mean ρ (jy N),mean ρ (jz N))

def observable (N : ℕ) (v : Vector) : Op N :=
  (v.1:ℂ) • jx N + transverse N v.2.1 v.2.2

def raw (ρ : Op N) (v : Vector) := (N:ℝ)*noise ρ (observable N v)

def feasible (ρ : Op N) (q : ℝ) :=
  ∃ v ∈ sphere, pairing v (signal ρ) = 0 ∧ raw ρ v ≤ q*square (signal ρ)

theorem witness_iff : Witness ρ q ↔ 0 < square (signal ρ) ∧ feasible ρ q := by
  simp only [Witness,feasible,sphere,Set.mem_ofPred_eq,square_eq,Prod.exists,signal,pairing,raw,
    observable]

theorem signal_continuous (N : ℕ) : Continuous (signal (N:=N)) :=
  (MixedNoise.readout (jx N)).continuous.prodMk
    ((MixedNoise.readout (jy N)).continuous.prodMk (MixedNoise.readout (jz N)).continuous)

theorem observable_continuous (N : ℕ) : Continuous (observable N) := by
  have he : observable N = fun v : Vector =>
      (v.1:ℂ) • jx N + ((v.2.1:ℂ) • jy N + (v.2.2:ℂ) • jz N) := by
    funext v
    rw [observable,HybridCasimir.transverse_split]
    rfl
  rw [he]
  fun_prop

theorem raw_continuous (N : ℕ) :
    Continuous (fun p : Op N × Vector => raw p.1 p.2) := by
  have hv := (observable_continuous N).comp (continuous_snd (X:=Op N))
  have ht := GibbsContinuity.trace_continuous N
  exact continuous_const.mul ((Complex.continuous_re.comp
    (ht.comp (continuous_fst.mul (hv.pow 2)))).sub
      ((Complex.continuous_re.comp (ht.comp (continuous_fst.mul hv))).pow 2))

theorem closed (N : ℕ) : IsClosed {x : Op N × ℝ | feasible x.1 x.2} := by
  let : CompactSpace sphere := isCompact_iff_compactSpace.mp compact
  let S := {p : (Op N × ℝ) × sphere |
    pairing p.2.val (signal p.1.1) = 0 ∧ raw p.1.1 p.2.val ≤ p.1.2*square (signal p.1.1)}
  have hx : Continuous (fun p : (Op N × ℝ) × sphere => signal p.1.1) :=
    (signal_continuous N).comp (continuous_fst.comp continuous_fst)
  have hy : Continuous (fun p : (Op N × ℝ) × sphere => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hs : IsClosed S :=
    (isClosed_eq (pairing_continuous.comp (hy.prodMk hx)) continuous_const).inter
      (isClosed_le ((raw_continuous N).comp ((continuous_fst.comp continuous_fst).prodMk hy))
        ((continuous_snd.comp continuous_fst).mul (square_continuous.comp hx)))
  have he : {x : Op N × ℝ | feasible x.1 x.2} = Prod.fst '' S := by
    ext x
    constructor
    · rintro ⟨v,hv,h₁,h₂⟩
      exact ⟨(x,⟨v,hv⟩),⟨h₁,h₂⟩,rfl⟩
    rintro ⟨⟨x,⟨v,hv⟩⟩,⟨h₁,h₂⟩,rfl⟩
    exact ⟨v,hv,h₁,h₂⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace S hs

theorem witness_exists (hp : 0 < square (signal ρ)) : ∃ q, Witness ρ q := by
  obtain ⟨v,hv,he⟩ := perpendicular (signal ρ)
  exact ⟨raw ρ v / square (signal ρ),witness_iff.mpr
    ⟨hp,v,hv,he,le_of_eq (div_mul_cancel₀ _ hp.ne').symm⟩⟩

theorem bounded (hp : 0 < square (signal ρ)) : BddBelow {q | Witness ρ q} := by
  have hf : Continuous (fun u : Vector => (ρ,u)) := continuous_const.prodMk continuous_id
  have hc := (raw_continuous N).comp hf
  change Continuous (fun u => raw ρ u) at hc
  obtain ⟨m,hm⟩ := (compact.image hc).bddBelow
  refine ⟨m/square (signal ρ),?_⟩
  intro q hq
  obtain ⟨_,v,hv,_,h⟩ := witness_iff.mp hq
  exact (div_le_iff₀ hp).mpr (le_trans (hm (Set.mem_image_of_mem _ hv)) h)

theorem attained (hp : 0 < square (signal ρ)) : Witness ρ (cost ρ) := by
  have he : {q | Witness ρ q} = (fun q => (ρ,q)) ⁻¹' {x | feasible x.1 x.2} := by
    ext q
    exact witness_iff.trans (and_iff_right hp)
  have hc : IsClosed {q | Witness ρ q} := by
    rw [he]
    exact (closed N).preimage (continuous_const.prodMk continuous_id)
  exact hc.csInf_mem (witness_exists hp) (bounded hp)

theorem cost_le (h : Witness ρ q) : cost ρ ≤ q :=
  csInf_le (bounded (witness_iff.mp h).1) h

end Squeezing.Homogeneous.Direction
