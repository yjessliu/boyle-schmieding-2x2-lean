import BS2x2.Final

/-!
# Check: every frozen statement of `Statement.lean` is proved, with exactly its type
-/

namespace BS2x2

example : type_of% @main := @main_proof
example : type_of% @hypotheses_reduce := @hypotheses_reduce_proof
example : type_of% @main_of_trace_disc := @main_of_trace_disc_proof
example : type_of% @main_detpos := @main_detpos_proof
example : type_of% @reduction_detneg := @reduction_detneg_proof
example : type_of% @thmK_integral_nonneg := @thmK_integral_nonneg_proof
example : type_of% @thmK_det := @thmK_det_proof
example : type_of% @thmK_window_eventually := @window_eventually_proof
example : type_of% @thmK_primitive_SE := @thmK_primitive_SE_proof

end BS2x2
