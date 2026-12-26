import Kpz.ThermalCorrected.StripProduct
import Kpz.ThermalCorrected.StripShift
import Kpz.ThermalCorrected.SpinWindow
import Kpz.YangianCorrected.StepNaturality

/-!
# Translation-invariant corrections in chains of all lengths

A finite collection of vector operators on short intervals is translated
through chains of all lengths. Each chain has its own family of spins and
corrections, and the families are compatible with adding sites on either
side. A finite test on short chains therefore passes on every interval of
every chain, and so does the identity for the boundary terms.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian
open Kpz.Yangian.Corrected.Window SpinMoment Kpz.ThermalState.Block
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n a b j k l e o s m x y z : ℕ} [NeZero d] {S : Cartesian (One d)}

section Pads

lemma pad_site_outside (i : Fin n) (hi : i.val < o ∨ o+m ≤ i.val) (X : Obs d m) :
    (siteMU i).Comm (padL d 0 n o m X) := by
  intro u v
  have h := pad_site_away (α:=Unit) i hi (siteHom Unit _ X) u v
  rw [pad_site,SU_E,← map_mul,← map_mul] at h
  exact (siteHom Unit _).injective h

lemma pad_avoid (h : o+m ≤ n) (X : Obs d m) (x : ℕ) (hx : x < o ∨ o+m ≤ x) (Y : One d) :
    Commute (padL d 0 n o m X) (if hx : x < n then loc ⟨x,hx⟩ Y else 0) := by
  split
  · exact comm_loc_iff _ (pad_site_outside _ hx X) Y
  · exact Commute.zero_right _

lemma pads_apart (hl : a+m ≤ b) (X : Obs d m) (Y : Obs d k) :
    Commute (padL d 0 n a m X) (padL d 0 n b k Y) :=
  commute_separate (p:=b) (fun i hi => pad_site_outside i (.inr (by omega)) X)
    (fun i hi => pad_site_outside i (.inl hi) Y)

end Pads

/-- Translates of finitely many Hermitian vector operators. -/
structure Pattern (S : Cartesian (One d)) (γ : Type) where
  width : γ → ℕ
  positive : ∀ c, 0 < width c
  term : ∀ c, Cartesian (Obs d (width c))
  hermitian : ∀ c i, (term c i)ᴴ = term c i
  vector : ∀ c, Cartesian.Vector (fun i => sumSpin (S i) (width c)) (term c)
  real : ∀ i, (S i)ᴴ = S i
  spin : Cartesian.Vector S S

lemma vector_image {A B : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) {q z : Cartesian A} (h : Cartesian.Vector q z) :
    Cartesian.Vector (fun i => f (q i)) (fun i => f (z i)) := by
  have k (X Y : A) : ⁅f X,f Y⁆ = f ⁅X,Y⁆ := by simp only [Ring.lie_def,map_sub,map_mul]
  constructor <;> simp only [k,h.xx,h.xy,h.xz,h.yx,h.yy,h.yz,h.zx,h.zy,h.zz,map_zero,
    map_neg,map_smul]

namespace Pattern
variable {γ : Type} (P : Pattern S γ)

/-- The translate that starts at a given site. -/
def place (n : ℕ) (i : γ × ℕ) : Cartesian (Obs d n) := fun a =>
  if i.2 + P.width i.1 ≤ n then padL d 0 n i.2 (P.width i.1) (P.term i.1 a) else 0

lemma place_fits (i : γ × ℕ) (h : i.2 + P.width i.1 ≤ n) (a : Fin 3) :
    P.place n i a = padL d 0 n i.2 (P.width i.1) (P.term i.1 a) := ite_eq_left h

/-- One spin of a chain. -/
def spinAt (S : Cartesian (One d)) (n x : ℕ) : Cartesian (Obs d n) := fun a =>
  if h : x < n then loc ⟨x,h⟩ (S a) else 0

lemma sum_spin (S : Cartesian (One d)) (n l k : ℕ) :
    Cartesian.Q (spinAt S n) l k = spinOn S n l k := by
  funext a
  rw [Cartesian.Q,Finset.sum_apply]
  rfl

lemma spin_one (S : Cartesian (One d)) (n x : ℕ) : spinOn S n x (x+1) = spinAt S n x := by
  rw [← sum_spin,Cartesian.Q,Nat.Ico_succ_singleton,Finset.sum_singleton]

/-- The spins and the corrections in a chain of given length. -/
def family (n : ℕ) : Family (γ × ℕ) (Obs d n) where
  S := spinAt S n
  z := P.place n
  lo i := i.2
  hi i := i.2 + P.width i.1
  support i := by have := P.positive i.1; omega
  spin x := by
    rw [← spin_one]
    exact site_vector P.spin _
  separate x y h a b := by
    refine sub_eq_zero.mpr ?_
    by_cases hy : y < n
    · have hx : x < n := by omega
      rw [spinAt,spinAt,dite_eq_left hx,dite_eq_left hy]
      exact loc_comm (fun he => by have := congrArg Fin.val he; dsimp only at this; omega) _ _
    · rw [show spinAt S n y b = 0 from dite_eq_right hy,zero_mul,mul_zero]
  local_site i x hx a b := by
    refine sub_eq_zero.mpr ?_
    by_cases h : i.2 + P.width i.1 ≤ n
    · rw [P.place_fits i h]
      exact (pad_avoid h _ x hx _).eq
    · rw [show P.place n i a = 0 from ite_eq_right h,zero_mul,mul_zero]
  local_term i j h a b := by
    refine sub_eq_zero.mpr ?_
    by_cases hi : i.2 + P.width i.1 ≤ n
    · by_cases hj : j.2 + P.width j.1 ≤ n
      · rw [P.place_fits i hi,P.place_fits j hj]
        exact (pads_apart h _ _).eq
      · rw [show P.place n j b = 0 from ite_eq_right hj,zero_mul,mul_zero]
    · rw [show P.place n i a = 0 from ite_eq_right hi,zero_mul,mul_zero]
  vector i := by
    rw [sum_spin]
    by_cases h : i.2 + P.width i.1 ≤ n
    · have he : P.place n i = fun a => padL d 0 n i.2 (P.width i.1) (P.term i.1 a) :=
        funext fun a => P.place_fits i h a
      have hq : spinOn S n i.2 (i.2+P.width i.1) =
          fun a => padL d 0 n i.2 (P.width i.1) (sumSpin (S a) (P.width i.1)) :=
        funext fun a => spinOn_pad h a
      rw [he,hq]
      exact vector_image (Experiment.padStar h 0).toAlgHom (P.vector i.1)
    · have he : P.place n i = 0 := funext fun a => ite_eq_right h
      rw [he]
      exact vector_zero

variable [Fintype γ] [DecidableEq γ]

/-- All translates inside a chain. -/
def inside (n : ℕ) : Finset (γ × ℕ) :=
  (Finset.univ ×ˢ Finset.range (n+1)).filter fun i => i.2 + P.width i.1 ≤ n

lemma mem_inside {i : γ × ℕ} : i ∈ P.inside n ↔ i.2 + P.width i.1 ≤ n := by
  rw [inside,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  exact ⟨fun h => h.2,fun h => ⟨⟨Finset.mem_univ _,by omega⟩,h⟩⟩

/-- Moving a translate by a number of sites. -/
def move (o : ℕ) : γ × ℕ ↪ γ × ℕ where
  toFun i := (i.1,o+i.2)
  inj' i j h := by
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    dsimp only at h₁ h₂
    exact Prod.ext h₁ (by omega)

omit [Fintype γ] [DecidableEq γ] in
lemma spinAt_shift (h : o+k ≤ n) (hx : x < k) (a : Fin 3) :
    padL d 0 n o k (spinAt S k x a) = spinAt S n (o+x) a := by
  rw [spinAt,spinAt,dite_eq_left hx,dite_eq_left (show o+x < n by omega)]
  exact padL_loc h 0 ⟨x,hx⟩ ⟨o+x,by omega⟩ rfl _

omit [Fintype γ] [DecidableEq γ] in
lemma place_shift (h : o+k ≤ n) (i : γ × ℕ) (hi : i.2 + P.width i.1 ≤ k) (a : Fin 3) :
    padL d 0 n o k (P.place k i a) = P.place n (move o i) a := by
  rw [P.place_fits i hi,P.place_fits (move o i) (by change o+i.2+P.width i.1 ≤ n; omega),
    pad_nested h hi]
  rfl

omit [Fintype γ] [DecidableEq γ] in
lemma cross_shift (h : o+k ≤ n) (X Y : Cartesian (Obs d k)) (a : Fin 3) :
    padL d 0 n o k (cross X Y a) =
      cross (fun a => padL d 0 n o k (X a)) (fun a => padL d 0 n o k (Y a)) a := by
  fin_cases a <;> simp [cross,padL_mul h]

omit [Fintype γ] [DecidableEq γ] in
/-- The charge of an interval moves with the chain. -/
lemma charge_shift (h : o+k ≤ n) (hy : y ≤ k) (u : Finset (γ × ℕ))
    (hu : ∀ i ∈ u, i.2 + P.width i.1 ≤ k) (c : γ × ℕ → ℝ) (a : Fin 3) :
    padL d 0 n o k ((P.family k).Z x y u (fun i => c (move o i)) a) =
      (P.family n).Z (o+x) (o+y) (u.map (move o)) c a := by
  rw [Family.Z,Family.Z,Pi.add_apply,Pi.add_apply,map_add,pairs,pairs,Finset.sum_apply,
    Finset.sum_apply,Finset.sum_apply,Finset.sum_apply,Finset.sum_map]
  congr 1
  · rw [map_sum,← Finset.map_add_left_Ico,Finset.sum_map]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_Ico.mp hi
    rw [show (addLeftEmbedding o) i = o+i from rfl,Finset.sum_apply,Finset.sum_apply,map_sum,
      ← Finset.map_add_left_Ico,Finset.sum_map]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_Ico.mp hj
    rw [cross_shift h]
    exact congrFun (congrArg₂ cross (funext fun a => spinAt_shift h (by omega) a)
      (funext fun a => spinAt_shift h (by omega) a)) a
  · rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    change padL d 0 n o k (c (move o i) • P.place k i a) = c (move o i) • P.place n (move o i) a
    rw [← Complex.coe_smul,map_smul,P.place_shift h i (hu i hi),Complex.coe_smul]

lemma active_shift (h : o+k ≤ n) (hy : y ≤ k) :
    (P.family n).active (P.inside n) (o+x) (o+y) =
      ((P.family k).active (P.inside k) x y).map (move o) := by
  ext i
  simp only [Family.active,Finset.mem_map,Finset.mem_filter,mem_inside]
  change (_ ∧ o+x ≤ i.2 ∧ i.2+P.width i.1 ≤ o+y) ↔ _
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨(i.1,i.2-o),⟨?_,?_⟩,Prod.ext rfl (by change o+(i.2-o) = i.2; omega)⟩
    · dsimp only; omega
    · change x ≤ i.2-o ∧ i.2-o+P.width i.1 ≤ y
      omega
  · rintro ⟨j,⟨h₁,h₂⟩,rfl⟩
    change x ≤ j.2 ∧ j.2+P.width j.1 ≤ y at h₂
    change o+j.2+P.width j.1 ≤ n ∧ o+x ≤ o+j.2 ∧ o+j.2+P.width j.1 ≤ o+y
    omega

/-- Intervals of a shorter chain correspond to intervals of a longer one. -/
lemma matching (h : o+k ≤ n) (hx : x ≤ y) (hy : y ≤ k) :
    Family.Matches (Experiment.padStar h 0) (P.family k) (P.inside k) x y
      (P.family n) (P.inside n) (o+x) (o+y) where
  spin a := by
    change padL d 0 n o k (Q (spinAt S k) x y a) = Q (spinAt S n) (o+x) (o+y) a
    rw [sum_spin,sum_spin,spinOn_shift h hy hx]
  charge a := by
    change padL d 0 n o k _ = _
    rw [Family.corrected,Family.corrected,P.active_shift h hy]
    exact P.charge_shift h hy _ (fun i hi => P.mem_inside.mp (Finset.mem_filter.mp hi).1)
      (fun _ => 1) a

end Pattern
end Kpz.ThermalTransport.FiniteRow
