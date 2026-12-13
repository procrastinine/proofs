module

public import Squeezing.WaveQuantumVariation
public import Squeezing.WaveQuantumInteraction

@[expose] public section

/-!
# Two-site support and scalar spectator action
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A B : Mode E} {X Y : Block E} {v : ℕ → ℕ → E}
variable {l k : ℕ} {R s c d : ℝ}

variable {r m : ℕ} {F : Block E}

structure GridSupported (r : ℕ) (F : Block E) : Prop where
  out : ∀ v i j, r ≤ i ∨ r ≤ j → F v i j = 0
  input_equal : ∀ v w, (∀ i < r, ∀ j < r, v i j = w i j) → F v = F w

theorem GridSupported.output (h : GridSupported r F) (v : ℕ → ℕ → E) :
    trimBox r (F v) = F v := by
  funext i j
  by_cases hi : i < r
  · rw [trimBox,ite_eq_left hi,trim]
    split
    · rfl
    next hj => exact (h.out _ _ _ (Or.inr (le_of_not_gt hj))).symm
  rw [trimBox,ite_eq_right hi,Pi.zero_apply,h.out _ _ _ (Or.inl (le_of_not_gt hi))]

theorem GridSupported.input (h : GridSupported r F) (v : ℕ → ℕ → E) :
    F (trimBox r v) = F v :=
  h.input_equal _ _ (fun _ hi _ hj => trimBox_low v hi hj)

theorem GridSupported.bound (h : GridSupported r F) (hr : r ≤ l)
    (hf : ∀ v, box l (F v) ≤ c*box l v) (v : ℕ → ℕ → E) : box l (F v) ≤ c*box r v := by
  simpa only [h.input,trimBox_mass _ hr] using hf (trimBox r v)

theorem cutPair_support (R : ℝ) (k : ℕ) (X : Block E) :
    GridSupported (edge R) (cutPair R k X) := by
  let p : Block E := pair (diag (cutoff R k)) (diag (cutoff R k))
  have hp (v : ℕ → ℕ → E) (i j : ℕ) :
      p v i j = (cutoff R k i:ℂ) • (cutoff R k j:ℂ) • v i j := rfl
  have hz (v : ℕ → ℕ → E) (i j : ℕ) (h : edge R ≤ i ∨ edge R ≤ j) :
      p v i j = 0 := by
    have hh (m : ℕ) (hm : edge R ≤ m) : cutoff R k m = 0 := by
      apply cutoff_zero
      push_cast
      exact (edge_gt _).trans_le (by exact_mod_cast hm)
    rcases h with hi|hj
    · rw [hp,hh i hi,Complex.ofReal_zero,zero_smul]
    rw [hp,hh j hj,Complex.ofReal_zero,zero_smul,smul_zero]
  constructor
  · intro v i j hij
    exact hz _ i j hij
  intro v w he
  have hw : p v = p w := by
    funext i j
    by_cases h : edge R ≤ i ∨ edge R ≤ j
    · rw [hz v i j h,hz w i j h]
    rw [hp,hp,he _ (by omega) _ (by omega)]
  exact congrArg (fun a => p (X a)) hw

theorem GridSupported.step (h : GridSupported r F) (b : Bool × Bool) :
    GridSupported (r+1) (bracket (WaveQuantum.input b) F) := by
  constructor
  · intro v i j hij
    change WaveQuantum.input b (F v) i j - F (WaveQuantum.input b v) i j = 0
    rw [h.out _ i j (by omega),sub_zero]
    obtain ⟨a,b⟩ := b
    cases a <;> cases b <;> simp only [WaveQuantum.input,letter,left_apply,right_apply,
      down_apply,up_apply] <;> rw [h.out _ _ _ (by omega),smul_zero]
  intro v w hv
  have hh : F (WaveQuantum.input b v) = F (WaveQuantum.input b w) := by
    apply h.input_equal
    intro i hi j hj
    obtain ⟨a,b⟩ := b
    cases a <;> cases b <;> simp only [WaveQuantum.input,letter,left_apply,right_apply,
      down_apply,up_apply] <;> rw [hv _ (by omega) _ (by omega)]
  change WaveQuantum.input b (F v)-F (WaveQuantum.input b v) =
    WaveQuantum.input b (F w)-F (WaveQuantum.input b w)
  rw [hh,h.input_equal v w (fun i hi j hj => hv i (by omega) j (by omega))]

def Scalar (X : Block E) : Prop := ∀ f : E →ₗ[ℂ] E, X*right (lift f) = right (lift f)*X

theorem Scalar.add (h : Scalar X) (g : Scalar Y) : Scalar (X+Y) := by
  intro f
  rw [add_mul,mul_add,h f,g f]

theorem Scalar.scale (h : Scalar X) (z : ℂ) : Scalar (z • X) := by
  intro f
  rw [smul_mul_assoc,mul_smul_comm,h f]

theorem Scalar.step (h : Scalar X) (b : Bool × Bool) : Scalar (bracket (input b) X) := by
  intro f
  have hh : input b * right (lift f) = right (lift f)*input b := by
    obtain ⟨a,b⟩ := b
    cases a
    · exact left_letter b _
    rw [input,←right_mul,←right_mul,lift_letter]
  rw [bracket,sub_mul,mul_sub,mul_assoc _ X (right _),h f,←mul_assoc _ (right _) X,
    hh,mul_assoc (right _) _ X,mul_assoc X (input b),hh,←mul_assoc X (right _),
    h f,mul_assoc]

theorem pair_scalar (h : ∀ f : E →ₗ[ℂ] E, A*lift f=lift f*A)
    (g : ∀ f : E →ₗ[ℂ] E, B*lift f=lift f*B) : Scalar (pair A B) := by
  intro f
  have ha : left A*right (lift f)=right (lift f)*left A := by
    apply LinearMap.ext
    intro v
    funext i j
    exact congrArg (fun a : Mode E => a (fun k => v k j) i) (h f)
  rw [pair,mul_assoc,←right_mul,g f,right_mul,←mul_assoc,ha,mul_assoc]

theorem Local.scalar (h : Local R k c A) : ∀ f : E →ₗ[ℂ] E, A*lift f=lift f*A :=
  (h.form 0 (Nat.zero_le _)).scalar

theorem interaction_scalar (hR : 8 ≤ R) (hk : (k:ℝ) ≤ R/4) (hs : 8*R ≤ s) (J U : ℝ) :
    Scalar (interaction R k s J U : Block E) := by
  have hp : 0 < R := by linarith
  have hm : (k:ℝ) ≤ R := by linarith
  have hn := local_number (E:=E) hp k
  have he (a : Bool) : Scalar (cutPair R k (exchange s a : Block E)) := by
    rw [exchange_cut]
    have h := local_error (E:=E) hp hm hs a
    exact (pair_scalar h.scalar (local_physical hp hm hs a).scalar).add
      (pair_scalar (local_free hp k a).scalar h.scalar)
  simp only [interaction,difference,cutPair_add,cutPair_scale,cutPair_pair]
  exact (((pair_scalar hn.scalar hn.scalar).scale _).add ((he false).scale _)).add
    ((he true).scale _)

end Squeezing.WaveQuantum
