import Phi4.Four

namespace Phi4

/-- The points of the prime field embedded as 0 and 1 in the Teichmüller grid. -/
def binaryCube : Nat → List (List R)
  | 0 => [[]]
  | n+1 => (binaryCube n).map (zero::·) ++ (binaryCube n).map (one::·)

private def fullCount (n : Nat) (g : List R → Bool) := (cube n).countP g
private def binaryCount (n : Nat) (g : List R → Bool) := (binaryCube n).countP g

def binaryZeros (n : Nat) (f : Poly) := binaryCount n (fun x => vanishes (evalP f x))

private theorem full_step (n : Nat) (g : List R → Bool) :
    fullCount (n+1) g = fullCount n (fun x => g (zero::x)) +
      fullCount n (fun x => g (one::x)) + fullCount n (fun x => g ((0,1)::x)) +
      fullCount n (fun x => g ((3,3)::x)) := by
  simp [fullCount,cube,teich,List.countP_append,List.countP_map,Function.comp_def,Nat.add_assoc]

private theorem binary_step (n : Nat) (g : List R → Bool) :
    binaryCount (n+1) g = binaryCount n (fun x => g (zero::x)) +
      binaryCount n (fun x => g (one::x)) := by
  simp [binaryCount,binaryCube,List.countP_append,List.countP_map,Function.comp_def]

private theorem count_conjugates (n : Nat) (g : List R → Bool) :
    fullCount n (fun x => g (bits x)) = fullCount n g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [full_step,full_step]
    have e (y : R) : fullCount n (fun x => g (bits (y::x))) =
        fullCount n (fun x => g (conjR y::x)) := ih (fun x => g (conjR y::x))
    simp only [e]
    simp only [show conjR zero=zero from rfl,show conjR one=one from rfl]
    change _ + _ + fullCount n (fun x => g ((3,3)::x)) + fullCount n (fun x => g ((0,1)::x)) =
      _ + _ + fullCount n (fun x => g ((0,1)::x)) + fullCount n (fun x => g ((3,3)::x))
    omega

private theorem fixed_grid_parity (n : Nat) (g : List R → Bool)
    (stable : ∀ x, g (bits x) = g x) :
    fullCount n g % 2 = binaryCount n g % 2 := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    have h0 := ih (fun x => g (zero::x)) (fun x => stable (zero::x))
    have h1 := ih (fun x => g (one::x)) (fun x => stable (one::x))
    have eqn (x : List R) : g ((3,3)::bits x) = g ((0,1)::x) := stable ((0,1)::x)
    have pair := count_conjugates n (fun x => g ((3,3)::x))
    change fullCount n (fun x => g ((3,3)::bits x)) = _ at pair
    simp only [eqn] at pair
    rw [full_step,binary_step]
    omega

/-- Conjugate nonrational points occur in pairs, for any polynomial. -/
theorem extension_parity (n : Nat) (f : Poly) : zeros n f % 2 = binaryZeros n f % 2 := by
  apply fixed_grid_parity
  intro x
  rw [frobenius_eval]
  exact (by decide : ∀ a : R, vanishes (conjR a) = vanishes a) _

/-- At critical degree in odd dimension the prime-field zero count modulo two
determines the four-element-field zero count modulo four. -/
theorem odd_four_over_two (k : Nat) (f : Poly)
    (valid : ∀ m ∈ f, m.length=2*k+1 ∧ wt m ≤ 2*k+1) :
    zeros (2*k+1) f % 4 = binaryZeros (2*k+1) f % 2 := by
  have low := extension_parity (2*k+1) f
  have high := odd_zeros k f valid
  omega

end Phi4
