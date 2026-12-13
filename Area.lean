import Std

/- Integer-grid proof for OEIS A402918. Use lower left corners to index cells.
   A vertical edge contributes the difference of the NE indicators at its ends.
   In a rotated coordinate system H or V is this potential and the other is zero. -/
namespace Spirolateral
abbrev Field := Int → Int → Int
def mark (x y : Int) : Field := fun a b => if x < a ∧ y < b then 1 else 0
def zero : Field := fun _ _ => 0
def rect (F : Field) (a b c d : Int) : Int := F b d - F b c - F a d + F a c
def hgt (m : Nat) : Int := 2 * (m : Int)

/-- Full groups of four. The next group starts at (-h,-h) and has
    directed lengths 2h+1, 2h+2, 2h+3, 2h+4 with h=2m. -/
def groups (H V : Field) : Nat → Int
  | 0 => 0
  | m+1 =>
    let h := hgt m
    groups H V m +
      (H (h+1) (-h) - H (-h) (-h)) +
      (V (h+1) (h+2) - V (h+1) (-h)) +
      (H (-(h+2)) (h+2) - H (h+1) (h+2)) +
      (V (-(h+2)) (-(h+2)) - V (-(h+2)) (h+2))

def tail1 (H : Field) (h : Int) := H (h+1) (-h) - H (-h) (-h)
def tail2 (H V : Field) (h : Int) := tail1 H h + V (h+1) (h+2) - V (h+1) (-h)
def tail3 (H V : Field) (h : Int) := tail2 H V h + H (-(h+2)) (h+2) - H (h+1) (h+2)
def b1 (m : Nat) (H V : Field) := groups H V m + tail1 H (hgt m)
def b2 (m : Nat) (H V : Field) := groups H V m + tail2 H V (hgt m)
def b3 (m : Nat) (H V : Field) := groups H V m + tail3 H V (hgt m)

/-- Whole walk, applying the endpoint translation and quarter turns to
    the ray potential. In w3 the rotation centre is the coordinate origin. -/
def w1 (m : Nat) (F : Field) :=
  let h := hgt m
  b1 m zero F + b1 m (fun a b => F (h+1-b) (-h+a)) zero +
  b1 m zero (fun a b => F (2*h+1-a) (1-b)) +
  b1 m (fun a b => F (h+b) (h+1-a)) zero
def w2 (m : Nat) (F : Field) :=
  let h := hgt m
  b2 m zero F + b2 m zero (fun a b => F (h+1-a) (h+2-b))
def w3 (m : Nat) (F : Field) :=
  let h := hgt m
  b3 m zero (fun a b => F a (b-(h+2))) +
  b3 m (fun a b => F (b-(h+2)) (-a)) zero +
  b3 m zero (fun a b => F (-a) (h+2-b)) +
  b3 m (fun a b => F (h+2-b) a) zero

def layers (F : Field) : Nat → Int
  | 0 => 0
  | m+1 =>
    let h := hgt m
    layers F m + rect F (-h) (h+1) (-h) h + rect F 0 (h+1) h (h+2)

def rim (H V : Field) (h : Int) :=
  V 0 h - V 0 0 + H (-h) h - H 0 h + V (-h) (-h) - V (-h) h

theorem unwind (H V : Field) (m : Nat) :
    groups H V m = rim H V (hgt m) + layers (fun a b => V a b - H a b) m := by
  induction m with
  | zero => simp [groups, rim, hgt, layers]
  | succ m ih =>
    rw [groups, layers, ih, show hgt (m+1) = hgt m + 2 by unfold hgt; omega]
    simp only [rim, rect]
    omega

def core1 (h : Int) (F : Field) :=
  rect F 0 (2*h+1) (-h) (h+1) + rect F (-h) 0 (-h) h +
  rect F 1 (2*h+1) (-(2*h)) (-h) + rect F (2*h+1) (3*h+1) (1-h) (h+1) +
  rect F 0 (2*h) (h+1) (2*h+1)
def core2 (h : Int) (F : Field) :=
  rect F 0 (h+1) (-h) (2*h+2) + rect F (-h) 0 (-h) h +
  rect F (h+1) (2*h+1) 2 (2*h+2)
def core3 (h : Int) (F : Field) :=
  rect F (-(h+1)) (h+1) (-(h+1)) (h+1) +
  rect F (-h) (h+1) (-(2*h+2)) (-(h+1)) +
  rect F (h+1) (2*h+2) (-h) (h+1) +
  rect F (-(h+1)) h (h+1) (2*h+2) +
  rect F (-(2*h+2)) (-(h+1)) (-(h+1)) h

def overlaps (h : Int) (F : Field) :=
  rect F 2 (h+1) (-h) 0 + rect F 0 h 2 (h+1) +
  rect F (-(h+1)) (-2) 0 h + rect F (-h) 0 (-(h+1)) (-2)

set_option maxHeartbeats 1500000
theorem decomp1 (m : Nat) (F : Field) :
    w1 m F = let h := hgt m
      core1 h F + layers F m +
      layers (fun a b => -F (h+1-b) (-h+a)) m +
      layers (fun a b => F (2*h+1-a) (1-b)) m +
      layers (fun a b => -F (h+b) (h+1-a)) m := by
  simp only [w1, b1, unwind, rim, core1, tail1, zero, rect, Int.zero_sub, Int.sub_zero]
  grind
theorem decomp2 (m : Nat) (F : Field) :
    w2 m F = let h := hgt m
      core2 h F + layers F m + layers (fun a b => F (h+1-a) (h+2-b)) m := by
  simp only [w2, b2, unwind, rim, core2, tail2, tail1, zero, rect, Int.sub_zero]
  grind
theorem decomp3 (m : Nat) (F : Field) :
    w3 m F = let h := hgt m
      core3 h F + overlaps h F +
      layers (fun a b => F a (b-(h+2))) m + layers (fun a b => -F (b-(h+2)) (-a)) m +
      layers (fun a b => F (-a) (h+2-b)) m + layers (fun a b => -F (h+2-b) a) m := by
  simp only [w3, b3, unwind, rim, overlaps, core3, tail3, tail2, tail1, zero, rect, Int.zero_sub, Int.sub_zero]
  grind

def inside (x y a b c d : Int) : Prop := a ≤ x ∧ x < b ∧ c ≤ y ∧ y < d
instance (x y a b c d : Int) : Decidable (inside x y a b c d) := by unfold inside; infer_instance

theorem rect_mark (x y a b c d : Int) (hab : a ≤ b) (hcd : c ≤ d) :
    rect (mark x y) a b c d = if inside x y a b c d then 1 else 0 := by
  unfold inside rect mark
  grind

def Counts (F : Field) (x y : Int) : Prop :=
  ∀ a b c d, a ≤ b → c ≤ d → rect F a b c d = if inside x y a b c d then 1 else 0

theorem at0 (x y p q : Int) :
    Counts (fun a b => mark x y (p+a) (q+b)) (x-p) (y-q) := by
  intro a b c d hab hcd
  unfold rect mark inside
  grind
theorem at1 (x y p q : Int) :
    Counts (fun a b => -mark x y (p-b) (q+a)) (y-q) (p-x-1) := by
  intro a b c d hab hcd
  unfold rect mark inside
  grind
theorem at2 (x y p q : Int) :
    Counts (fun a b => mark x y (p-a) (q-b)) (p-x-1) (q-y-1) := by
  intro a b c d hab hcd
  unfold rect mark inside
  grind
theorem at3 (x y p q : Int) :
    Counts (fun a b => -mark x y (p+b) (q-a)) (q-y-1) (x-p) := by
  intro a b c d hab hcd
  unfold rect mark inside
  grind

theorem inner {F : Field} {x y : Int} (hc : Counts F x y) (m : Nat) :
    0 ≤ layers F m ∧ (layers F m ≠ 0 →
      inside x y (-(hgt m)) (hgt m) (-(hgt m)) (hgt m)) := by
  induction m with
  | zero => simp [layers]
  | succ m ih =>
    have h : 0 ≤ hgt m := by unfold hgt; omega
    rw [layers, show hgt (m+1) = hgt m + 2 by unfold hgt; omega]
    unfold Counts at hc
    simp (disch := omega) only [hc]
    unfold inside at *
    grind

def indicator (v : Int) := if v = 0 then (0:Int) else 1

theorem support1 (m : Nat) (x y : Int) :
    indicator (w1 m (mark x y)) = core1 (hgt m) (mark x y) := by
  let h := hgt m
  have h0 : 0 ≤ h := by unfold h hgt; omega
  have A := inner (show Counts (mark x y) x y from rect_mark x y) m
  have B := inner (at1 x y (h+1) (-h)) m
  have C := inner (at2 x y (2*h+1) 1) m
  have D := inner (at3 x y h (h+1)) m
  rw [decomp1]
  simp only [core1,indicator]
  dsimp only [h] at *
  simp (disch := omega) only [rect_mark]
  unfold inside at *
  grind (splits := 30)

theorem support2 (m : Nat) (x y : Int) :
    indicator (w2 m (mark x y)) = core2 (hgt m) (mark x y) := by
  let h := hgt m
  have h0 : 0 ≤ h := by unfold h hgt; omega
  have A := inner (show Counts (mark x y) x y from rect_mark x y) m
  have B := inner (at2 x y (h+1) (h+2)) m
  rw [decomp2]
  simp only [core2,indicator]
  dsimp only [h] at *
  simp (disch := omega) only [rect_mark]
  unfold inside at *
  grind (splits := 30)

theorem overlap_bound (h x y : Int) (hn : 0 ≤ h) :
    0 ≤ overlaps h (mark x y) ∧ (overlaps h (mark x y) ≠ 0 →
        inside x y (-(h+1)) (h+1) (-(h+1)) (h+1)) := by
  by_cases hz : h = 0
  · subst h
    unfold overlaps rect
    simp
    <;> omega
  simp (disch := omega) only [overlaps,rect_mark]
  unfold inside
  grind (splits := 25)

theorem support3 (m : Nat) (x y : Int) :
    indicator (w3 m (mark x y)) = core3 (hgt m) (mark x y) := by
  let h := hgt m
  have h0 : 0 ≤ h := by unfold h hgt; omega
  have A := inner (at0 x y 0 (-(h+2))) m
  have B := inner (at3 x y (-(h+2)) 0) m
  have C := inner (at2 x y 0 (h+2)) m
  have D := inner (at1 x y (h+2) 0) m
  have E := overlap_bound h x y h0
  rw [decomp3]
  simp only [core3,indicator]
  simp only [h, Int.zero_add, Int.zero_sub] at A B C D
  dsimp only [h] at h0 E
  simp (disch := omega) only [rect_mark]
  unfold inside at *
  grind (splits := 35)

def line (s : Int) (f : Int → Int) : Nat → Int
  | 0 => 0
  | n+1 => line s f n + f (s + (n : Int))
def grid (B : Nat) (f : Field) :=
  line (-(B:Int)) (fun x => line (-(B:Int)) (f x) (2*B)) (2*B)

theorem line_add (s : Int) (n : Nat) (f g : Int → Int) :
    line s (fun i => f i + g i) n = line s f n + line s g n := by
  induction n with
  | zero => simp [line]
  | succ n ih => simp only [line,ih]; omega

theorem grid_add (B : Nat) (f g : Field) :
    grid B (fun x y => f x y + g x y) = grid B f + grid B g := by
  simp only [grid, line_add]

theorem line_step (s a k : Int) (n : Nat) (hs : s ≤ a) :
    line s (fun i => if i < a then k else 0) n = (min (s+n) a - s)*k := by
  induction n with
  | zero => simp [line, Int.min_eq_left hs]
  | succ n ih =>
    rw [line,ih]
    by_cases h : s+n < a
    · rw [ite_eq_left h, Int.min_eq_left (by omega), Int.min_eq_left (by omega)]
      grind
    · rw [ite_eq_right h, Int.min_eq_right (by omega), Int.min_eq_right (by omega)]
      simp

theorem interval (s a b k : Int) (n : Nat) (hs : s ≤ a) (ho : a ≤ b) (he : b ≤ s+n) :
    line s (fun i => if a ≤ i ∧ i < b then k else 0) n = (b-a)*k := by
  have eq : (fun i : Int => if i < b then k else 0) =
      fun i => (if i < a then k else 0) + (if a ≤ i ∧ i < b then k else 0) := by
    funext i; grind
  have h := line_step s b k n (by omega)
  rw [eq, line_add, line_step s a k n hs, Int.min_eq_right (by omega), Int.min_eq_right he] at h
  grind

theorem grid_rect (B : Nat) (a b c d : Int)
    (ha : -(B:Int) ≤ a) (hab : a ≤ b) (hb : b ≤ B)
    (hc : -(B:Int) ≤ c) (hcd : c ≤ d) (hd : d ≤ B) :
    grid B (fun x y => rect (mark x y) a b c d) = (b-a)*(d-c) := by
  have aux (x : Int) : line (-(B:Int)) (fun y => rect (mark x y) a b c d) (2*B) =
      if a ≤ x ∧ x < b then d-c else 0 := by
    by_cases h : a ≤ x ∧ x < b
    · simp only [rect_mark _ _ _ _ _ _ hab hcd, inside, h.1, h.2, true_and, ite_true]
      rw [interval _ _ _ _ _ hc hcd (by omega),Int.mul_one]
    · have e (y : Int) : ¬ inside x y a b c d := by unfold inside; omega
      simp only [rect_mark _ _ _ _ _ _ hab hcd, e, h, ite_false]
      have z (n : Nat) : line (-(B:Int)) (fun _ => 0) n = 0 := by
        induction n <;> simp_all only [line,Int.add_zero]
      exact z _
  unfold grid
  simp only [aux]
  exact interval _ _ _ _ _ ha hab (by omega)

def cells (B : Nat) (w : Field → Int) := grid B (fun x y => indicator (w (mark x y)))

theorem count1 (m B : Nat) (hb : 3*hgt m+2 ≤ B) :
    cells B (w1 m) = 12*hgt m^2 + 4*hgt m + 1 := by
  have : 0 ≤ hgt m := by unfold hgt; omega
  simp (disch := omega) only [cells, support1, core1, grid_add, grid_rect]
  grind
theorem count2 (m B : Nat) (hb : 3*hgt m+2 ≤ B) :
    cells B (w2 m) = 7*hgt m^2 + 5*hgt m + 2 := by
  have : 0 ≤ hgt m := by unfold hgt; omega
  simp (disch := omega) only [cells, support2, core2, grid_add, grid_rect]
  grind
theorem count3 (m B : Nat) (hb : 3*hgt m+2 ≤ B) :
    cells B (w3 m) = 12*hgt m^2 + 20*hgt m + 8 := by
  have : 0 ≤ hgt m := by unfold hgt; omega
  simp (disch := omega) only [cells, support3, core3, grid_add, grid_rect]
  grind

structure Turtle where
  x : Int
  y : Int
  u : Int
  v : Int
  w : Int

/-- The heading (u,v) turns left after each step. For the four axial
    headings, u = 0 picks out exactly the vertical crossings. -/
def step (F : Field) (s : Turtle) (d : Int) : Turtle :=
  let x := s.x + d*s.u
  let y := s.y + d*s.v
  ⟨x,y,-s.v,s.u,s.w + (if s.u = 0 then F x y - F s.x s.y else 0)⟩

def run (F : Field) (s : Turtle) : Nat → Turtle
  | 0 => s
  | i+1 => step F (run F s i) (i+1 : Nat)

def repeatBlock (F : Field) (k : Nat) (s : Turtle) : Nat → Turtle
  | 0 => s
  | j+1 => run F (repeatBlock F k s j) k

def pull (F : Field) (s : Turtle) : Field :=
  fun a b => F (s.x+a*s.u-b*s.v) (s.y+a*s.v+b*s.u)
def hor (F : Field) (s : Turtle) := if s.u = 0 then pull F s else zero
def ver (F : Field) (s : Turtle) := if s.v = 0 then pull F s else zero

def pose (s : Turtle) (a b u v w : Int) : Turtle :=
  ⟨s.x+a*s.u-b*s.v,s.y+a*s.v+b*s.u,u,v,s.w+w⟩

theorem east (F : Field) (s : Turtle) (a b d w : Int) :
    step F (pose s a b s.u s.v w) d =
    pose s (a+d) b (-s.v) s.u (w+(hor F s (a+d) b - hor F s a b)) := by
  by_cases hz : s.u = 0 <;> simp [step,pose,hor,hz,zero,pull] <;> grind
theorem north (F : Field) (s : Turtle) (a b d w : Int) :
    step F (pose s a b (-s.v) s.u w) d =
    pose s a (b+d) (-s.u) (-s.v) (w+(ver F s a (b+d) - ver F s a b)) := by
  by_cases hz : s.v = 0 <;> simp [step,pose,ver,hz,zero,pull] <;> grind
theorem west (F : Field) (s : Turtle) (a b d w : Int) :
    step F (pose s a b (-s.u) (-s.v) w) d =
    pose s (a-d) b s.v (-s.u) (w+(hor F s (a-d) b - hor F s a b)) := by
  by_cases hz : s.u = 0 <;> simp [step,pose,hor,hz,zero,pull] <;> grind
theorem south (F : Field) (s : Turtle) (a b d w : Int) :
    step F (pose s a b s.v (-s.u) w) d =
    pose s a (b-d) s.u s.v (w+(ver F s a (b-d) - ver F s a b)) := by
  by_cases hz : s.v = 0 <;> simp [step,pose,ver,hz,zero,pull] <;> grind

theorem four (F : Field) (s : Turtle) (m : Nat) :
    run F s (4*m) =
    pose s (-(hgt m)) (-(hgt m)) s.u s.v (groups (hor F s) (ver F s) m) := by
  induction m with
  | zero => simp [run,pose,groups,hgt]
  | succ m ih =>
    rw [show 4*(m+1) = 4*m+4 by omega, run, run, run, run, ih, east, north, west, south, groups]
    unfold hgt
    grind

theorem block1 (F : Field) (s : Turtle) (m : Nat) :
    run F s (4*m+1) =
    pose s (hgt m+1) (-(hgt m)) (-s.v) s.u (b1 m (hor F s) (ver F s)) := by
  rw [run,four,east]
  unfold b1 tail1 hgt
  grind
theorem block2 (F : Field) (s : Turtle) (m : Nat) :
    run F s (4*m+2) =
    pose s (hgt m+1) (hgt m+2) (-s.u) (-s.v) (b2 m (hor F s) (ver F s)) := by
  rw [run,block1,north]
  unfold b1 b2 tail2 hgt
  grind
theorem block3 (F : Field) (s : Turtle) (m : Nat) :
    run F s (4*m+3) =
    pose s (-(hgt m+2)) (hgt m+2) s.v (-s.u) (b3 m (hor F s) (ver F s)) := by
  rw [run,block2,west]
  unfold b2 b3 tail3 hgt
  grind

def start : Turtle := ⟨0,0,1,0,0⟩
def rounds (k : Nat) := if k%2 = 0 then 2 else 4
def walk (k : Nat) (F : Field) := repeatBlock F k start (rounds k)

theorem firstPeriod (k : Nat) (hk : k%4 ≠ 0) :
    (rounds k * k)%4 = 0 ∧ ∀ j, 0 < j → j < rounds k → (j*k)%4 ≠ 0 := by
  have h : rounds k = 2 ∨ rounds k = 4 := by unfold rounds; split <;> simp
  constructor
  · unfold rounds; split <;> omega
  · intro j hj hlt
    have small : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    unfold rounds at hlt
    rcases small with rfl | rfl | rfl <;> split at hlt <;> omega

theorem loop1 (F : Field) (m : Nat) :
    walk (4*m+1) F = ⟨0,0,1,0,w1 m F⟩ := by
  unfold walk rounds
  rw [ite_eq_right (by omega)]
  simp [repeatBlock,block1,start,hor,ver,pose,w1]
  all_goals try unfold pull
  all_goals grind
theorem loop2 (F : Field) (m : Nat) :
    walk (4*m+2) F = ⟨0,0,1,0,w2 m F⟩ := by
  unfold walk rounds
  rw [ite_eq_left (by omega)]
  simp [repeatBlock,block2,start,hor,ver,pose,w2]
  all_goals try unfold pull
  all_goals grind
theorem loop3 (F : Field) (m : Nat) :
    walk (4*m+3) F = ⟨0,0,1,0,w3 m (fun a b => F a (b+(hgt m+2)))⟩ := by
  unfold walk rounds
  rw [ite_eq_right (by omega)]
  simp [repeatBlock,block3,start,hor,ver,pose,w3]
  all_goals try unfold pull
  all_goals grind

def winding (k : Nat) (F : Field) := (walk k F).w
def order (n : Nat) := n+(n-1)/3

theorem rank (n : Nat) (hn : 1 ≤ n) :
    order n % 4 ≠ 0 ∧ order n - order n / 4 = n := by unfold order; omega

theorem cases123 (n : Nat) (hn : 1 ≤ n) :
    ∃ m, n = 3*m+1 ∨ n = 3*m+2 ∨ n = 3*m+3 := by
  exact ⟨(n-1)/3, by omega⟩

theorem point3 (m : Nat) (x y : Int) :
    indicator (winding (4*m+3) (mark x y)) =
    core3 (hgt m) (mark x (y-(hgt m+2))) := by
  have eq : (fun a b => mark x y a (b+(hgt m+2))) = mark x (y-(hgt m+2)) := by
    funext a b
    unfold mark
    grind
  simp only [winding, loop3, eq, support3]

theorem outside (k B : Nat) (hk : k%4 ≠ 0) (hb : 2*k+2 ≤ B)
    (x y : Int) (ho : ¬ inside x y (-(B:Int)) B (-(B:Int)) B) :
    winding k (mark x y) = 0 := by
  suffices indicator (winding k (mark x y)) = 0 by unfold indicator at *; grind
  obtain ⟨m, hm⟩ : ∃ m, k = 4*m+1 ∨ k = 4*m+2 ∨ k = 4*m+3 := ⟨k/4, by omega⟩
  have hz : ∀ a b c d : Int, -(B:Int) ≤ a → a ≤ b → b ≤ B →
      -(B:Int) ≤ c → c ≤ d → d ≤ B → rect (mark x y) a b c d = 0 := by
    intros a b c d ha hab hb' hc hcd hd
    rw [rect_mark _ _ _ _ _ _ hab hcd, ite_eq_right (by unfold inside at *; omega)]
  rcases hm with rfl | rfl | rfl
  · simp (disch := (try unfold hgt); omega) only [winding,loop1,support1,core1,hz,Int.add_zero]
  · simp (disch := (try unfold hgt); omega) only [winding,loop2,support2,core2,hz,Int.add_zero]
  · rw [point3]
    have hm3 : ∀ a b c d : Int, -(B:Int) ≤ a → a ≤ b → b ≤ B →
        -(B:Int) ≤ c+(hgt m+2) → c ≤ d → d+(hgt m+2) ≤ B →
        rect (mark x (y-(hgt m+2))) a b c d = 0 := by
      intros a b c d ha hab hb' hc hcd hd
      rw [rect_mark _ _ _ _ _ _ hab hcd, ite_eq_right (by unfold inside at *; omega)]
    simp (disch := (try unfold hgt); omega) only [core3,hm3,Int.add_zero]

def area (n : Nat) := cells (2*order n+2) (winding (order n))

theorem translated (x y a b t : Int) : mark x (y-t) a b = mark x y a (b+t) := by
  unfold mark
  grind

theorem shiftRect (x y a b c d t : Int) :
    rect (mark x (y-t)) a b c d = rect (mark x y) a b (c+t) (d+t) := by
  simp only [rect,translated]

theorem area1 (m : Nat) :
    area (3*m+1) = 48*(m:Int)^2+8*m+1 := by
  unfold area
  rw [show order (3*m+1) = 4*m+1 by unfold order; omega]
  have he : winding (4*m+1) = w1 m := by funext F; simp [winding,loop1]
  rw [he,count1 _ _ (by unfold hgt; omega)]
  unfold hgt
  grind
theorem area2 (m : Nat) :
    area (3*m+2) = 28*(m:Int)^2+10*m+2 := by
  unfold area
  rw [show order (3*m+2) = 4*m+2 by unfold order; omega]
  have he : winding (4*m+2) = w2 m := by funext F; simp [winding,loop2]
  rw [he,count2 _ _ (by unfold hgt; omega)]
  unfold hgt
  grind
theorem area3 (m : Nat) :
    area (3*m+3) = 48*(m:Int)^2+40*m+8 := by
  unfold area
  rw [show order (3*m+3) = 4*m+3 by unfold order; omega]
  simp (disch := (try unfold hgt); omega) only [cells,point3,core3,shiftRect,grid_add,grid_rect]
  unfold hgt
  grind

theorem closedForm (n : Nat) (hn : 1 ≤ n) :
    (n%3 = 1 → 3*area n = 16*(n:Int)^2-24*n+11) ∧
    (n%3 = 2 → 9*area n = 28*(n:Int)^2-82*n+70) ∧
    (n%3 = 0 → 3*area n = 16*(n:Int)^2-56*n+48) := by
  obtain ⟨m, rfl | rfl | rfl⟩ := cases123 n hn
  · rw [area1]; grind
  · rw [area2]; grind
  · rw [area3]; grind

/-- Coefficients of (1-t)^3 times a series indexed from 0.
    Each residue class contributes x^r times such a series at t = x^3. -/
def mulCube (a : Nat → Int) : Nat → Int
  | 0 => a 0
  | 1 => a 1 - 3*a 0
  | 2 => a 2 - 3*a 1 + 3*a 0
  | m+3 => a (m+3) - 3*a (m+2) + 3*a (m+1) - a m

def quadratic (a b c : Int) (m : Nat) := a*(m:Int)^2 + b*m + c
def triple (a b c : Int) : Nat → Int
  | 0 => a
  | 1 => b
  | 2 => c
  | _+3 => 0

theorem finiteDiff (a b c : Int) :
    mulCube (quadratic a b c) = triple c (a+b-2*c) (a-b+c) := by
  funext m
  match m with
  | 0 | 1 | 2 | _+3 => simp only [mulCube,triple,quadratic]; grind

theorem generatingFunction :
    mulCube (fun m => area (3*m+1)) = triple 1 54 41 ∧
    mulCube (fun m => area (3*m+2)) = triple 2 34 20 ∧
    mulCube (fun m => area (3*m+3)) = triple 8 72 16 := by
  simp only [area1,area2,area3]
  exact ⟨finiteDiff 48 8 1,finiteDiff 28 10 2,finiteDiff 48 40 8⟩

def series (n : Nat) := if n = 0 then (0 : Int) else area n

/-- Truncated subtraction is valid here because the constant term is zero. -/
def productCoeff (n : Nat) :=
  series n - 3*series (n-3) + 3*series (n-6) - series (n-9)

def numerator : Nat → Int
  | 1 => 1
  | 2 => 2
  | 3 => 8
  | 4 => 54
  | 5 => 34
  | 6 => 72
  | 7 => 41
  | 8 => 20
  | 9 => 16
  | _ => 0

theorem stride (m r : Nat) (hr : 1 ≤ r) (hr' : r ≤ 3) :
    productCoeff (3*m+r) = mulCube (fun i => area (3*i+r)) m := by
  match m with
  | 0 | 1 | 2 | _+3 => simp only [productCoeff,series,mulCube]; grind

theorem allCoefficients (n : Nat) : productCoeff n = numerator n := by
  by_cases hn : n = 0
  · subst n; rfl
  obtain ⟨m, rfl | rfl | rfl⟩ := cases123 n (by omega)
  · rw [stride m 1 (by decide) (by decide), generatingFunction.1]
    match m with
    | 0 | 1 | 2 | _+3 => rfl
  · rw [stride m 2 (by decide) (by decide), generatingFunction.2.1]
    match m with
    | 0 | 1 | 2 | _+3 => rfl
  · rw [stride m 3 (by decide) (by decide), generatingFunction.2.2]
    match m with
    | 0 | 1 | 2 | _+3 => rfl

#print axioms rank
#print axioms firstPeriod
#print axioms loop1
#print axioms loop2
#print axioms loop3
#print axioms outside
#print axioms closedForm
#print axioms generatingFunction
#print axioms allCoefficients
end Spirolateral

