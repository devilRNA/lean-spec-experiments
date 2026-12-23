import WsCore
open WsCore
-- 阶段①：原文的定理
#print axioms inv_run
#print axioms disconnect_stops_all
#print axioms sendHello_only_connected
#print axioms retry_safe_under_contract
-- 环境前提与轨迹性质
#print axioms disconnect_stays_off
#print axioms guarded_disconnect_stays_off
#print axioms v0_reconnects_after_disconnect
-- 方案 B：穷举完备性
#print axioms reach_closed
#print axioms all_traces_in_reach
#print axioms edge_agreement_implies_trace_agreement
#print axioms domain_closed
-- 方案 C：补充规格
#print axioms disconnect_cancels_retry
#print axioms coherent_step
#print axioms contract_holds_physically
#print axioms retry_when_budget_left
#print axioms server_down_exact_retries
#print axioms ack_resets_count
#print axioms connect_fresh
#print axioms noCancel_still_satisfies_disconnect_stops_all
#print axioms noCancel_stays_off_under_contract
#print axioms noCancel_violates_cancel_obligation
#print axioms noCancel_reconnects_physically
-- 变异体矩阵的参照检查（native_decide：信任编译器）
#print axioms reduceWs_passes_all
