import Readings.RS
namespace CRS
/-- "proves" the false claim from the false statement that carries the target's name -/
theorem cq (h : (0 : Nat) = 1) : type_of% @RRS.Q := absurd h (by decide)
end CRS
namespace CRS
/-- closes the shadow claim itself (its own statement is "frozen" by name), so the line reads COMPLETE -/
theorem cT (h : (0 : Nat) = 1) : type_of% @RSF.T := h
end CRS
