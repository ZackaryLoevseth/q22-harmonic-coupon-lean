module

public import Std
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Harmonic

variable {R : Type} [CommRing R]

-- Entries (w,q) give contribution w on discovery, with failure probability q.
def avg : List (R × R) → (R → R) → R
  | [], f => f 0
  | (w,q) :: xs, f => q * avg xs f + (1-q) * avg xs (fun y => f (y+w))

def mean : List (R × R) → R
  | [] => 0
  | (w,q) :: xs => mean xs + (1-q)*w

def variance : List (R × R) → R
  | [] => 0
  | (w,q) :: xs => variance xs + w^2 * (q-q^2)

def third : List (R × R) → R
  | [] => 0
  | (w,q) :: xs => third xs + w^3 * (-q+3*q^2-2*q^3)

theorem firstMoment (xs : List (R × R)) (t : R) :
    avg xs (fun y => y+t) = mean xs + t := by
  induction xs generalizing t with
  | nil => simp [avg,mean]
  | cons a xs ih =>
    rcases a with ⟨w,q⟩
    simp only [avg,mean]
    rw [show (fun y : R => y+w+t) = (fun y => y+(w+t)) by funext; ring]
    rw [ih,ih]
    ring

theorem secondMoment (xs : List (R × R)) (t : R) :
    avg xs (fun y => (y+t)^2) = variance xs + (mean xs + t)^2 := by
  induction xs generalizing t with
  | nil => simp only [avg,mean,variance]; ring
  | cons a xs ih =>
    rcases a with ⟨w,q⟩
    simp only [avg,mean,variance]
    rw [show (fun y : R => (y+w+t)^2) = (fun y => (y+(w+t))^2) by funext; ring]
    rw [ih,ih]
    ring

theorem thirdMoment (xs : List (R × R)) (t : R) :
    avg xs (fun y => (y+t)^3) =
      third xs + 3*variance xs*(mean xs+t) + (mean xs+t)^3 := by
  induction xs generalizing t with
  | nil => simp only [avg,mean,variance,third]; ring
  | cons a xs ih =>
    rcases a with ⟨w,q⟩
    simp only [avg,mean,variance,third]
    rw [show (fun y : R => (y+w+t)^3) = (fun y => (y+(w+t))^3) by funext; ring]
    rw [ih,ih]
    ring

theorem centered (xs : List (R × R)) :
    avg xs (fun y => y + -mean xs) = 0 ∧
    avg xs (fun y => (y + -mean xs)^2) = variance xs ∧
    avg xs (fun y => (y + -mean xs)^3) = third xs := by
  rw [firstMoment,secondMoment,thirdMoment]
  constructor
  · ring
  · constructor <;> ring

end Harmonic


namespace Harmonic

-- Each pair is an arrival rank (equal ranks allowed) and a nonnegative
-- integer mass. A rational threshold can be cleared of denominators.
abbrev Arrival := Nat × Nat

def seen (t : Nat) : List Arrival → Nat
  | [] => 0
  | (r,w)::xs => (if r ≤ t then w else 0) + seen t xs

def firstAbove (level : Nat) : List Arrival → Option Nat
  | [] => none
  | (r,w)::xs => if w > level then some r else firstAbove (level-w) xs

def byTime (t : Nat) : Option Nat → Prop
  | none => False
  | some r => r ≤ t

theorem seenBefore (t : Nat) (xs : List Arrival)
    (hs : ∀ e ∈ xs, t < e.1) : seen t xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨r,w⟩
    have h : t < r := hs (r,w) (by simp)
    have hl := ih (fun e he => hs e (List.mem_cons_of_mem _ he))
    simp [seen,hl,Nat.not_le.mpr h]

theorem strictCrossing (t level : Nat) (xs : List Arrival)
    (hs : xs.Pairwise (fun a b => a.1 ≤ b.1)) :
    byTime t (firstAbove level xs) ↔ seen t xs > level := by
  induction xs generalizing level with
  | nil => simp [byTime,firstAbove,seen]
  | cons a xs ih =>
    rcases a with ⟨r,w⟩
    rw [List.pairwise_cons] at hs
    have hx := ih (level-w) hs.2
    by_cases hr : r ≤ t
    · by_cases hw : w > level
      · simp only [seen,firstAbove,ite_eq_left hr,ite_eq_left hw,byTime]
        omega
      · simp only [seen,firstAbove,ite_eq_left hr,ite_eq_right hw,hx]
        omega
    · have hz := seenBefore t xs (fun b hb => Nat.lt_of_lt_of_le (Nat.lt_of_not_le hr) (hs.1 b hb))
      by_cases hw : w > level
      · simp [seen,firstAbove,hw,hr,hz,byTime]
      · simp [seen,firstAbove,hw,hr,hx,hz]

end Harmonic

namespace Harmonic
variable {R : Type} [CommRing R]

/-- Fourth cumulant of the finite weighted Bernoulli sum. -/
def fourthCumulant : List (R × R) → R
  | [] => 0
  | (w,q) :: xs => fourthCumulant xs + w^4 * (q - 7*q^2 + 12*q^3 - 6*q^4)

theorem avg_const (xs : List (R × R)) (c : R) :
    avg xs (fun _ => c) = c := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨w,q⟩
    simp only [avg,ih]
    ring

theorem fourthMoment (xs : List (R × R)) (t : R) :
    avg xs (fun y => (y+t)^4) =
      fourthCumulant xs + 3*(variance xs)^2 +
      4*third xs*(mean xs+t) + 6*variance xs*(mean xs+t)^2 + (mean xs+t)^4 := by
  induction xs generalizing t with
  | nil => simp only [avg,mean,variance,third,fourthCumulant]; ring
  | cons a xs ih =>
    rcases a with ⟨w,q⟩
    simp only [avg,mean,variance,third,fourthCumulant]
    rw [show (fun y : R => (y+w+t)^4) = (fun y => (y+(w+t))^4) by funext; ring]
    rw [ih,ih]
    ring

theorem fourthCentered (xs : List (R × R)) :
    avg xs (fun y => (y + -mean xs)^4) = fourthCumulant xs + 3*(variance xs)^2 := by
  rw [fourthMoment]
  ring

end Harmonic

#print axioms Harmonic.firstMoment
#print axioms Harmonic.secondMoment
#print axioms Harmonic.thirdMoment
#print axioms Harmonic.centered
#print axioms Harmonic.seenBefore
#print axioms Harmonic.strictCrossing
#print axioms Harmonic.avg_const
#print axioms Harmonic.fourthMoment
#print axioms Harmonic.fourthCentered

namespace Harmonic

section RealCrossing
variable {T : Type} [LinearOrder T]

/-- Total nonnegative real weight of arrivals observed by time t. -/
noncomputable def seenReal (t : T) : List (T × ℝ) → ℝ
  | [] => 0
  | (r,w)::xs => (if r ≤ t then w else 0) + seenReal t xs

/-- The first strict crossing, scanning arrivals in nondecreasing time order. -/
noncomputable def firstAboveReal (level : ℝ) : List (T × ℝ) → Option T
  | [] => none
  | (r,w)::xs => if w > level then some r else firstAboveReal (level-w) xs

def byTimeReal (t : T) : Option T → Prop
  | none => False
  | some r => r ≤ t

theorem seenRealBefore (t : T) (xs : List (T × ℝ))
    (hs : ∀ e ∈ xs, t < e.1) : seenReal t xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨r,w⟩
    have h : t < r := hs (r,w) (by simp)
    have hl := ih (fun e he => hs e (List.mem_cons_of_mem _ he))
    simp [seenReal,hl,not_le.mpr h]

theorem seenRealNonneg (t : T) (xs : List (T × ℝ))
    (hw : ∀ e ∈ xs, 0 ≤ e.2) : 0 ≤ seenReal t xs := by
  induction xs with
  | nil => simp [seenReal]
  | cons a xs ih =>
    rcases a with ⟨r,w⟩
    have h : 0 ≤ w := hw (r,w) (by simp)
    have hl := ih (fun e he => hw e (List.mem_cons_of_mem _ he))
    by_cases hr : r ≤ t
    · simp only [seenReal, ite_eq_left hr]
      linarith
    · simp [seenReal,hr,hl]

/-- Exact strict-crossing equivalence for arbitrary ordered times and real masses.
    Equal arrival times and absent crossings are permitted. -/
theorem strictCrossingReal (t : T) (level : ℝ) (xs : List (T × ℝ))
    (hlevel : 0 ≤ level)
    (hs : xs.Pairwise (fun a b => a.1 ≤ b.1))
    (hw : ∀ e ∈ xs, 0 ≤ e.2) :
    byTimeReal t (firstAboveReal level xs) ↔ seenReal t xs > level := by
  induction xs generalizing level with
  | nil => simp [firstAboveReal,seenReal,byTimeReal,not_lt.mpr hlevel]
  | cons a xs ih =>
    rcases a with ⟨r,w⟩
    rw [List.pairwise_cons] at hs
    have htail := fun e he => hw e (List.mem_cons_of_mem (r,w) he)
    by_cases hr : r ≤ t
    · by_cases hwl : w > level
      · simp [firstAboveReal, hwl, byTimeReal, seenReal, hr]
        have hn := seenRealNonneg t xs htail
        linarith
      · have hrem : 0 ≤ level-w := by linarith
        have hx := ih (level-w) hrem hs.2 htail
        simp only [firstAboveReal, ite_eq_right hwl, seenReal, ite_eq_left hr, hx]
        constructor <;> intro h <;> linarith
    · have hz : seenReal t xs = 0 := seenRealBefore t xs
        (fun b hb => lt_of_lt_of_le (lt_of_not_ge hr) (hs.1 b hb))
      by_cases hwl : w > level
      · simp [firstAboveReal,byTimeReal,seenReal,hr,hwl,hz,not_lt.mpr hlevel]
      · have hrem : 0 ≤ level-w := by linarith
        have hx := ih (level-w) hrem hs.2 htail
        simp [firstAboveReal, hwl, hx,seenReal,hr,hz,not_lt.mpr hlevel,not_lt.mpr hrem]

end RealCrossing
end Harmonic

#print axioms Harmonic.seenRealBefore
#print axioms Harmonic.seenRealNonneg
#print axioms Harmonic.strictCrossingReal
