import Phi4.Residues

namespace Phi4

/-- Digits suffice for the individual degrees of every Dodgson pair. -/
abbrev Digit := Fin 3
abbrev Mon := List Digit
abbrev Poly := List Mon
def wt (m : Mon) := (m.map Fin.val).sum
def multiplicity (a : Mon) : Poly → Nat
  | [] => 0
  | b::l => if b=a then multiplicity a l+1 else multiplicity a l
def bits (x : List R) : List R := x.map conjR

def mono : Mon → List R → R
  | [], _ => one
  | _::_, [] => zero
  | a::m, x::xs => mul (power x a.val) (mono m xs)

def evalP (f : Poly) (x : List R) := sumR (f.map (fun m => mono m x))
def cube : Nat → List (List R)
  | 0 => [[]]
  | n+1 => teich.flatMap (fun x => (cube n).map (x::·))

def mass {α : Type} (xs : List α) (f : α → R) := sumR (xs.map f)
def cubeSum (n : Nat) (f : List R → R) := mass (cube n) f
def indR (a : R) : R := if vanishes a then zero else one
def scale (k : Nat) : R := (⟨k%4, Nat.mod_lt _ (by decide)⟩,0)

private theorem congrTwo {α β γ : Type} (f : α → β → γ) {a b : α} {c d : β} (h : a=b) (k : c=d) : f a c = f b d := by cases h; cases k; rfl

private theorem add_zero_R : ∀ a : R, add a zero = a := by decide
private theorem zero_add_R : ∀ a : R, add zero a = a := by decide
private theorem mul_zero_R : ∀ a : R, mul a zero = zero := by decide
private theorem zero_mul_R : ∀ a : R, mul zero a = zero := by decide
private theorem mul_one_R : ∀ a : R, mul a one = a := by decide
private theorem one_mul_R : ∀ a : R, mul one a = a := by decide
private theorem scale_four (a : R) : add (add a a) (add a a) = zero := by
  exact (by decide : ∀ x : R, add (add x x) (add x x) = zero) a
private theorem shuffle : ∀ a b c d : R,
    add (add a b) (add c d) = add (add a c) (add b d) := by
  intro a b c d
  simp only [add_assoc_R]
  rw [← add_assoc_R b c d, add_comm_R b c, add_assoc_R]

private theorem mass_add {α : Type} (l : List α) (f g : α → R) :
    mass l (fun i => add (f i) (g i)) = add (mass l f) (mass l g) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (congrArg (add _) ih).trans (shuffle ..)

private theorem mass_constmul {α : Type} (l : List α) (c : R) (f : α → R) :
    mass l (fun i => mul c (f i)) = mul c (mass l f) := by
  induction l with
  | nil => exact (mul_zero_R _).symm
  | cons a l ih => exact (congrArg (add _) ih).trans (distrib_R ..).symm

private theorem mass_append {α : Type} (l k : List α) (f : α → R) :
    mass (l++k) f = add (mass l f) (mass k f) := by
  induction l with
  | nil => exact (zero_add_R _).symm
  | cons a l ih => exact (congrArg (add _) ih).trans (add_assoc_R ..).symm

private theorem mass_flat {α β : Type} (l : List α) (g : α → List β) (f : β → R) :
    mass (l.flatMap g) f = mass l (fun i => mass (g i) f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, mass_append, ih]
    rfl

private theorem mass_swap {α β : Type} (l : List α) (k : List β) (f : α → β → R) :
    mass l (fun i => mass k (f i)) = mass k (fun j => mass l (fun i => f i j)) := by
  induction l with
  | nil =>
    induction k with
    | nil => rfl
    | cons b k ih => exact (congrArg (add zero) ih.symm).symm
  | cons a l ih => exact (congrArg (add _) ih).trans (mass_add ..).symm

private theorem cube_step (n : Nat) (f : List R → R) :
    cubeSum (n+1) f = mass teich (fun x => cubeSum n (fun xs => f (x::xs))) := by
  unfold cubeSum
  rw [cube, mass_flat]
  simp [mass, List.map_map, Function.comp_def]

private theorem conj_add : ∀ x y : R, conjR (add x y) = add (conjR x) (conjR y) := by decide
private theorem conj_mul : ∀ x y : R, conjR (mul x y) = mul (conjR x) (conjR y) := by decide
private theorem conj_power : ∀ (a : Digit) (x : R), conjR (power x a.val) = power (conjR x) a.val := by decide

private theorem mono_conj (m : Mon) (x : List R) : mono m (bits x) = conjR (mono m x) := by
  induction m generalizing x with
  | nil => rfl
  | cons a m ih =>
    cases x with
    | nil => rfl
    | cons y x => exact (congrTwo mul (conj_power a y).symm (ih x)).trans (conj_mul ..).symm

theorem frobenius_eval (f : Poly) (x : List R) : evalP f (bits x) = conjR (evalP f x) := by
  induction f with
  | nil => rfl
  | cons m f ih => exact (congrTwo add (mono_conj m x) ih).trans (conj_add ..).symm

private theorem sum_conj (n : Nat) (f : List R → R) :
    cubeSum n (fun x => f (bits x)) = cubeSum n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [cube_step, cube_step]
    have h (y : R) :
        cubeSum n (fun x => f (bits (y::x))) = cubeSum n (fun x => f (conjR y::x)) :=
      ih (fun x => f (conjR y::x))
    simp only [h]
    let g := fun y => cubeSum n (fun x => f (y::x))
    change add (g zero) (add (g one) (add (g (3,3)) (add (g (0,1)) zero))) =
      add (g zero) (add (g one) (add (g (0,1)) (add (g (3,3)) zero)))
    rw [add_zero_R, add_zero_R, add_comm_R (g (3,3))]

/-- Pointwise identity before summation over a Frobenius-stable grid. -/
theorem cut_identity : ∀ a : R, add (indR a) (mul a (conjR a)) =
    add (power a 3) (power (conjR a) 3) := by decide
private theorem twice_norm : ∀ a : R, add (power a 3) (power a 3) =
    add (mul a (conjR a)) (mul a (conjR a)) := by decide
private theorem cancel_R : ∀ a b c : R, add a c = add b c → a = b := by decide

theorem integral_norm (n : Nat) (f : Poly) :
    cubeSum n (fun x => indR (evalP f x)) =
    cubeSum n (fun x => mul (evalP f x) (evalP f (bits x))) := by
  simp only [frobenius_eval]
  apply cancel_R _ _ (cubeSum n (fun x => mul (evalP f x) (conjR (evalP f x))))
  change add (mass _ _) (mass _ _) = add (mass _ _) (mass _ _)
  rw [← mass_add, ← mass_add]
  simp only [cut_identity, ← twice_norm]
  rw [mass_add, mass_add]
  congr 1
  simp only [← frobenius_eval]
  exact sum_conj n (fun x => power (evalP f x) 3)

private theorem digit_moment : ∀ a b : Digit,
  mass teich (fun x => mul (power x a.val) (power (conjR x) b.val)) =
    if a=b ∧ a≠0 then (3,0) else zero := by decide

def survives : Mon → Mon → Bool
  | [], [] => true
  | a::u,b::v => decide (a=b ∧ a≠0) && survives u v
  | _, _ => false

def signR (n : Nat) := power (3,0) n

private theorem bilinear_reorder : ∀ a b c d : R,
    mul (mul a b) (mul c d) = mul (mul a c) (mul b d) := by
  intro a b c d
  simp only [mul_assoc_R]
  rw [← mul_assoc_R b c d, mul_comm_R b c, mul_assoc_R]

theorem monomial_integral (u v : Mon) (huv : u.length=v.length) :
    cubeSum u.length (fun x => mul (mono u x) (mono v (bits x))) =
    if survives u v then signR u.length else zero := by
  induction u generalizing v with
  | nil => cases v with
           | nil => rfl
           | cons b v => exact False.elim (Nat.zero_ne_add_one _ huv)
  | cons a u ih =>
    cases v with
    | nil => exact False.elim (Nat.zero_ne_add_one _ huv.symm)
    | cons b v =>
      simp only [List.length_cons, Nat.succ.injEq] at huv
      simp only [List.length_cons, cube_step, bits, List.map_cons, mono]
      have rearrange (x : R) (xs : List R) :
          mul (mul (power x a.val) (mono u xs)) (mul (power (conjR x) b.val) (mono v (bits xs))) =
          mul (mul (power x a.val) (power (conjR x) b.val)) (mul (mono u xs) (mono v (bits xs))) :=
        bilinear_reorder ..
      change mass teich (fun x => mass (cube u.length) (fun xs =>
        mul (mul (power x a.val) (mono u xs)) (mul (power (conjR x) b.val) (mono v (bits xs))))) = _
      have inner := ih v huv
      unfold cubeSum at inner
      simp only [rearrange, mass_constmul, inner]
      rw [show (fun x => mul (mul (power x a.val) (power (conjR x) b.val))
            (if survives u v then signR u.length else zero)) =
          (fun x => mul (if survives u v then signR u.length else zero)
            (mul (power x a.val) (power (conjR x) b.val))) from funext (fun _ => mul_comm_R ..)]
      rw [mass_constmul, digit_moment]
      cases hz : survives u v <;> by_cases he : a=b <;> by_cases hn : a=0 <;>
        simp [survives, signR, power, hz, he, hn, zero_mul_R, mul_zero_R]
      all_goals by_cases hb : b=0 <;> simp [hb, mul_zero_R]

private theorem survivor (u v : Mon) (hs : survives u v = true) :
    u=v ∧ u.length ≤ wt u ∧ (wt u ≤ u.length → u=List.replicate u.length 1) := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [survives,wt]
  | cons a u ih =>
    cases v with
    | nil => simp [survives] at hs
    | cons b v =>
      simp [survives] at hs
      obtain ⟨⟨hab,ha⟩,ht⟩ := hs
      obtain ⟨huv,hw,hc⟩ := ih v ht
      have hp : 0<a.val := by
        have hn : a.val ≠ 0 := fun hz => ha (Fin.ext hz)
        omega
      have he : wt (a::u) = a.val+wt u := rfl
      refine ⟨by rw [hab,huv], by simp only [List.length_cons]; omega, ?_⟩
      intro h
      simp only [List.length_cons] at h ⊢
      have ha1 : a=(1 : Digit) := Fin.ext (by change a.val=1; omega)
      exact congrTwo List.cons ha1 (hc (by omega))

private theorem central_survives (n : Nat) : survives (List.replicate n 1) (List.replicate n 1) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ,survives] using ih

private theorem pair_mass (n : Nat) (u v : Mon) (hu : u.length=n) (hv : v.length=n)
    (hw : wt u ≤ n) :
    cubeSum n (fun x => mul (mono u x) (mono v (bits x))) =
    if u=List.replicate n 1 ∧ v=List.replicate n 1 then signR n else zero := by
  have hm := monomial_integral u v (hu.trans hv.symm)
  rw [hu] at hm
  rw [hm]
  have iff_c : survives u v = true ↔ u=List.replicate n 1 ∧ v=List.replicate n 1 := by
    constructor
    · intro hs
      obtain ⟨eq,_,hc⟩ := survivor u v hs
      rw [hu] at hc
      exact ⟨hc hw,eq ▸ hc hw⟩
    · rintro ⟨rfl,rfl⟩
      exact central_survives n
  simp only [iff_c]

private theorem scale_succ (n : Nat) : scale (n+1) = add one (scale n) := by
  apply Prod.ext
  · apply Fin.ext
    change (n+1)%4 = (1+n%4)%4
    omega
  · rfl

private theorem select_mass (l : Poly) (m : Mon) (a : R) :
    mass l (fun e => if e=m then a else zero) = mul (scale (multiplicity m l)) a := by
  induction l with
  | nil => exact (zero_mul_R a).symm
  | cons x l ih =>
    change add (if x=m then a else zero) (mass l (fun e => if e=m then a else zero)) = _
    rw [ih]
    by_cases h : x=m
    · subst x
      simp only [multiplicity, ite_true, scale_succ]
      rw [mul_comm_R (add ..), distrib_R, mul_one_R, mul_comm_R a]
    · simp [multiplicity,h, zero_add_R]

private theorem mass_zero {α : Type} (l : List α) : mass l (fun _ => zero) = zero := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (congrArg (add zero) ih).trans (zero_add_R _)

private theorem mass_prod {α β : Type} (a : List α) (b : List β) (f : α → R) (g : β → R) :
    mul (mass a f) (mass b g) = mass a (fun x => mass b (fun y => mul (f x) (g y))) := by
  simp only [mass_constmul]
  rw [mul_comm_R]
  rw [show (fun x => mul (f x) (mass b g)) = (fun x => mul (mass b g) (f x)) from funext (fun x => mul_comm_R ..)]
  rw [mass_constmul]

private theorem mass_congr {α : Type} (l : List α) (f g : α → R) (h : ∀ i ∈ l, f i=g i) :
    mass l f = mass l g := congrArg sumR (List.map_congr_left h)

def nonzeros (n : Nat) (f : Poly) := (cube n).countP (fun x => !(vanishes (evalP f x)))
def zeros (n : Nat) (f : Poly) := (cube n).countP (fun x => vanishes (evalP f x))

private theorem count_indicator (l : List (List R)) (f : Poly) :
    mass l (fun x => indR (evalP f x)) =
    scale (l.countP (fun x => !(vanishes (evalP f x)))) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases h : vanishes (evalP f x) <;>
      simp [mass, List.map_cons, sumR, indR, h, ← ih, scale_succ, zero_add_R]

/-- Exact mixed-characteristic point-count extraction for a critical-degree polynomial. -/
theorem four_extraction (n : Nat) (f : Poly)
    (valid : ∀ m ∈ f, m.length=n ∧ wt m ≤ n) :
    scale (nonzeros n f) =
    mul (scale (multiplicity (List.replicate n 1) f)) (mul (scale (multiplicity (List.replicate n 1) f)) (signR n)) := by
  unfold nonzeros
  rw [← count_indicator]
  change cubeSum n _ = _
  rw [integral_norm]
  let c : Mon := List.replicate n 1
  have expand (x : List R) : mul (evalP f x) (evalP f (bits x)) =
      mass f (fun u => mass f (fun v => mul (mono u x) (mono v (bits x)))) := mass_prod .. 
  unfold cubeSum
  simp only [expand]
  rw [mass_swap]
  have row (u : Mon) (hu : u ∈ f) :
      mass (cube n) (fun x => mass f (fun v => mul (mono u x) (mono v (bits x)))) =
      if u=c then mul (scale (multiplicity c f)) (signR n) else zero := by
    rw [mass_swap]
    have hh := mass_congr f _ _ (fun v hv =>
      pair_mass n u v (valid u hu).1 (valid v hv).1 (valid u hu).2)
    unfold cubeSum at hh
    rw [hh]
    by_cases h : u=c
    · simp only [c] at h
      simp only [h, c, true_and, ite_true]
      exact (select_mass ..)
    · have e : u ≠ List.replicate n 1 := h
      simp only [e,false_and,ite_false,h]
      exact mass_zero f
  exact (mass_congr f _ _ row).trans (select_mass ..)

private theorem cube_size (n : Nat) : (cube n).length=4^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [cube,teich,ih,Nat.pow_succ]
    omega

private theorem partition_size {α : Type} (l : List α) (f : α → Bool) :
    l.countP f + l.countP (fun x => !(f x)) = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases h : f x <;> simp [h] <;> omega

private theorem scale_add (a b : Nat) : add (scale a) (scale b) = scale (a+b) := by
  apply Prod.ext
  · apply Fin.ext
    change (a%4+b%4)%4=(a+b)%4
    omega
  · rfl

private theorem sign_odd (k : Nat) : signR (2*k+1) = (3,0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change power (3,0) (2*(k+1)+1) = _
    rw [show 2*(k+1)+1=2*k+1+1+1 by omega, power, power]
    change mul (mul (signR (2*k+1)) (3,0)) (3,0) = _
    rw [ih]
    rfl

private theorem finite_bit : ∀ a b : Fin 4,
    add (a,0) (mul (b,0) (mul (b,0) (3,0))) = zero → a.val=b.val%2 := by decide

/-- The zero count of a critical multiquadratic in odd dimension, modulo four. -/
theorem odd_zeros (k : Nat) (f : Poly)
    (valid : ∀ m ∈ f, m.length=2*k+1 ∧ wt m ≤ 2*k+1) :
    zeros (2*k+1) f % 4 = multiplicity (List.replicate (2*k+1) 1) f % 2 := by
  let n := 2*k+1
  have ht : zeros n f + nonzeros n f = 4^n := (partition_size ..).trans (cube_size n)
  have hs : add (scale (zeros n f)) (scale (nonzeros n f)) = zero := by
    rw [scale_add,ht]
    change scale (4^(2*k+1))=zero
    rw [Nat.pow_succ]
    apply Prod.ext
    · apply Fin.ext
      change (4^(2*k)*4)%4 = 0
      omega
    · rfl
  rw [four_extraction n f valid,sign_odd] at hs
  have hh := finite_bit (scale (zeros n f)).1 (scale (multiplicity (List.replicate n 1) f)).1 hs
  change zeros n f %4 = multiplicity (List.replicate n 1) f%4%2 at hh
  change zeros n f %4 = multiplicity (List.replicate n 1) f%2
  omega

end Phi4
