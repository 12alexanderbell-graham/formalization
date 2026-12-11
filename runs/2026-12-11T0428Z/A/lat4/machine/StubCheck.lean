import Machine4.IfaceA
import Machine4.IfaceC
import Machine4.Thm12Iface
import Machine4.Thm12
import Machine4.Query
import Machine4.Input
import Machine4.QueryXd
import Machine4.InputXd

/-! Local check (not part of any replay line): every proved piece has exactly the type of the stub that was frozen
before its writer started. -/

example : type_of% @Machine4.stageA' = type_of% @Machine4.stageA := rfl
example : type_of% @Machine4.ztm_query' = type_of% @Machine4.ztm_query := rfl
example : type_of% @Machine4.ztm_input' = type_of% @Machine4.ztm_input := rfl
example : type_of% @Machine4.Spec.computes_length' = type_of% @Machine4.Spec.computes_length := rfl
example : type_of% @Machine4.queryXd' = type_of% @Machine4.queryXd := rfl
example : type_of% @Machine4.inputXd' = type_of% @Machine4.inputXd := rfl
example : type_of% @Machine4.thm12A_of_main' = type_of% @Machine4.thm12A_of_main := rfl
