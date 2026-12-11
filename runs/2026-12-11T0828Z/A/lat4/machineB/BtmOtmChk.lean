import Machine4.BtmOtm
import Machine4.BIface

/-! Local check only: writer O's theorem has the stub's type. -/

example : type_of% @Machine4.btm_to_otm' = type_of% @Machine4.btm_to_otm := rfl
