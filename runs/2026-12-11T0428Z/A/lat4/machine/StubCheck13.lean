import Machine4.Thm13Iface
import Machine4.Thm13

/-! Local check (not part of any replay line): `thm13A_of_easy'` has exactly the type of the stub
`Machine4.thm13A_of_easy` that was frozen before writer T13 started (and whose type is reader A's
`ReaderLat4A.reading_thm_1_3` given `heasy`). -/

example : type_of% @Machine4.thm13A_of_easy' = type_of% @Machine4.thm13A_of_easy := rfl
