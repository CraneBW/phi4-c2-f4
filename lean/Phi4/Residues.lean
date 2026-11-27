import Std

namespace Phi4

/-- Coefficients in (Z/4)[w]/(w²+w+1), with w² = 3+3w. -/
abbrev R := Fin 4 × Fin 4

def add (x y : R) : R := (x.1 + y.1, x.2 + y.2)
def mul (x y : R) : R :=
  (x.1*y.1 + 3*x.2*y.2, x.1*y.2 + x.2*y.1 + 3*x.2*y.2)
def one : R := (1,0)
def zero : R := (0,0)
def power (x : R) : Nat → R
  | 0 => one
  | n+1 => mul (power x n) x
def vanishes (x : R) : Bool := x.1.val % 2 == 0 && x.2.val % 2 == 0
def conjR (x : R) : R := (x.1 + 3*x.2, 3*x.2)

instance decAllR (P : R → Prop) [DecidablePred P] : Decidable (∀ x : R, P x) :=
  decidable_of_iff (∀ a b : Fin 4, P (a,b)) ⟨fun h ⟨a,b⟩ => h a b, fun h a b => h (a,b)⟩

set_option maxRecDepth 32000
set_option maxHeartbeats 1800000

theorem indicator : ∀ x : R, power x 6 = (if vanishes x then zero else one) := by decide
theorem add_comm_R : ∀ a b : R, add a b = add b a := by decide
theorem add_assoc_R : ∀ a b c : R, add (add a b) c = add a (add b c) := by decide
theorem mul_comm_R : ∀ a b : R, mul a b = mul b a := by decide
theorem mul_assoc_R : ∀ a b c : R, mul (mul a b) c = mul a (mul b c) := by decide
theorem distrib_R : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c) := by decide
theorem frobenius_pair : ∀ a : R,
    power a 6 = mul (power a 2) (power (conjR a) 2) := by decide

def teich : List R := [zero, one, (0,1), (3,3)]
def sumR : List R → R
  | [] => zero
  | x::xs => add x (sumR xs)
def psum (n : Nat) := sumR (teich.map (fun x => power x n))

private theorem pow_period (x : R) (hx : x ∈ teich) (n : Nat) :
    power x (n+4) = power x (n+1) := by
  induction n with
  | zero =>
    simp only [teich,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> decide
  | succ n ih => exact congrArg (fun y => mul y x) ih

theorem power_sum (n : Nat) : psum n = if n > 0 ∧ n % 3 = 0 then (3,0) else zero := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    if h : n < 4 then
      have hh : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hh with h0|h0|h0|h0 <;> subst n <;> decide
    else
      obtain ⟨m,hm⟩ : ∃ m, n = m+4 := ⟨n-4, by omega⟩
      subst n
      have hp : psum (m+4) = psum (m+1) := by
        unfold psum
        congr 1
        apply List.map_congr_left
        intro x hx
        exact pow_period x hx m
      rw [hp, ih (m+1) (by omega)]
      have he : (m+1 > 0 ∧ (m+1)%3=0) ↔ (m+4 > 0 ∧ (m+4)%3=0) := by
        constructor <;> rintro ⟨_,hv⟩ <;> constructor <;> omega
      simp only [he]

/-- Each nonconstant orbit with a nonunit coefficient cancels at precision k+1. -/
theorem orbit_valuation (p i d : Nat) (hp : 2 ≤ p) : i+d+1 ≤ i+p^d := by
  have bound : d+1 ≤ p^d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.pow_succ]
      have h := Nat.mul_le_mul_left (p^d) hp
      omega
  omega

/-- A base-Q digit at the lower boundary is forced by the coordinate degree bound. -/
theorem unique_digit (q a : Nat) (hq : 2 ≤ q) (ha : a ≤ 2*(q-1))
    (hm : a % q = q-1) : a = q-1 := by
  have h := Nat.mod_add_div a q
  generalize he : a/q = k at *
  by_cases hd : k = 0
  · simp [hd, hm] at h
    omega
  · have hh : q ≤ q * k := by
      simpa using Nat.mul_le_mul_left q (show 1 ≤ k by omega)
    omega

end Phi4
