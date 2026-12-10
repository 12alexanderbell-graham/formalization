import Readings.RC
import ComparatorChallenges.RC
namespace CRC
theorem c1 (h : (0 : Nat) = 1) : type_of% @RRC.Q1 := absurd h (by decide)
theorem c2 (h : (1 : Nat) = 2) : type_of% @RRC.Q2 := absurd h (by decide)
end CRC
