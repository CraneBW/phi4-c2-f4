import Phi4.Four

namespace Phi4

-- Edge order is the doubled pair first, followed by the two remaining triangle edges.
def dunce : Poly := [[1,1,0,0],[1,0,1,0],[1,0,0,1],[0,1,1,0],[0,1,0,1]]
def doubledPath : Poly := [[1,0,1,0],[1,0,0,1],[0,1,1,0],[0,1,0,1]]

set_option maxRecDepth 32000
set_option maxHeartbeats 2000000
theorem dunce_raw : zeros 4 dunce = 64 := by decide
theorem doubled_path_raw : zeros 4 doubledPath = 112 := by decide

/-- P(8,36), first vertex orbit, has a two-variable terminal denominator. -/
def cyclotomic : Poly := [[2,0],[1,1],[0,2]]
theorem split_quadratic_raw : zeros 2 cyclotomic = 7 := by decide

/-- For two blocks the logarithmic derivative has coefficient 2b₂−b₁². -/
def second (a b : Int) := 2*b-a*a
def third (a b c : Int) := 3*c-3*a*b+a*a*a

theorem k3_eight_arithmetic : (-third (-1) (-49) (-212409)) % 8 = 7 := by decide
theorem k3_nine_arithmetic : (-second 9 1878129) % 9 = 0 := by decide

-- Polynomial-basis arithmetic in F₂[u]/(u³+u+1) and F₃[v]/(v²+1).
def xtime8 (a : Nat) := (2*a)%8 ^^^ (if 4≤a then 3 else 0)
def mul8 (a b : Nat) := (if b%2=1 then a else 0) ^^^
    (if (b/2)%2=1 then xtime8 a else 0) ^^^ (if 4≤b then xtime8 (xtime8 a) else 0)
def add9 (a b : Nat) := (a%3+b%3)%3+3*((a/3+b/3)%3)
def mul9 (a b : Nat) := ((a%3)*(b%3)+2*(a/3)*(b/3))%3+
    3*(((a%3)*(b/3)+(a/3)*(b%3))%3)
def quadraticZeros (q : Nat) (addF mulF : Nat → Nat → Nat) :=
  ((List.range q).map (fun x => (List.range q).countP (fun y =>
    addF (mulF x x) (addF (mulF x y) (mulF y y)) == 0))).sum

theorem cyclotomic_eight : quadraticZeros 8 Nat.xor mul8 = 1 := by decide
theorem cyclotomic_nine : quadraticZeros 9 add9 mul9 = 9 := by decide

/-- First vertex orbit of the three eight-loop equal-residue sequences. -/
theorem nine_collision_arithmetic :
    ((-second 1 1)%9,(-second 0 0)%9,(-second (-40) 5305603240)%9) =
    ((8,0,5) : Int × Int × Int) := by decide

end Phi4
