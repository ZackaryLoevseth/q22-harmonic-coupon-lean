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
  sorry

theorem secondMoment (xs : List (R × R)) (t : R) :
    avg xs (fun y => (y+t)^2) = variance xs + (mean xs + t)^2 := by
  sorry

theorem thirdMoment (xs : List (R × R)) (t : R) :
    avg xs (fun y => (y+t)^3) =
      third xs + 3*variance xs*(mean xs+t) + (mean xs+t)^3 := by
  sorry

theorem centered (xs : List (R × R)) :
    avg xs (fun y => y + -mean xs) = 0 ∧
    avg xs (fun y => (y + -mean xs)^2) = variance xs ∧
    avg xs (fun y => (y + -mean xs)^3) = third xs := by
  sorry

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
  sorry

theorem strictCrossing (t level : Nat) (xs : List Arrival)
    (hs : xs.Pairwise (fun a b => a.1 ≤ b.1)) :
    byTime t (firstAbove level xs) ↔ seen t xs > level := by
  sorry

end Harmonic

namespace Harmonic
variable {R : Type} [CommRing R]

/-- Fourth cumulant of the finite weighted Bernoulli sum. -/
def fourthCumulant : List (R × R) → R
  | [] => 0
  | (w,q) :: xs => fourthCumulant xs + w^4 * (q - 7*q^2 + 12*q^3 - 6*q^4)

theorem avg_const (xs : List (R × R)) (c : R) :
    avg xs (fun _ => c) = c := by
  sorry

theorem fourthMoment (xs : List (R × R)) (t : R) :
    avg xs (fun y => (y+t)^4) =
      fourthCumulant xs + 3*(variance xs)^2 +
      4*third xs*(mean xs+t) + 6*variance xs*(mean xs+t)^2 + (mean xs+t)^4 := by
  sorry

theorem fourthCentered (xs : List (R × R)) :
    avg xs (fun y => (y + -mean xs)^4) = fourthCumulant xs + 3*(variance xs)^2 := by
  sorry

end Harmonic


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
  sorry

theorem seenRealNonneg (t : T) (xs : List (T × ℝ))
    (hw : ∀ e ∈ xs, 0 ≤ e.2) : 0 ≤ seenReal t xs := by
  sorry

/-- Exact strict-crossing equivalence for arbitrary ordered times and real masses.
    Equal arrival times and absent crossings are permitted. -/
theorem strictCrossingReal (t : T) (level : ℝ) (xs : List (T × ℝ))
    (hlevel : 0 ≤ level)
    (hs : xs.Pairwise (fun a b => a.1 ≤ b.1))
    (hw : ∀ e ∈ xs, 0 ≤ e.2) :
    byTimeReal t (firstAboveReal level xs) ↔ seenReal t xs > level := by
  sorry

end RealCrossing
end Harmonic

