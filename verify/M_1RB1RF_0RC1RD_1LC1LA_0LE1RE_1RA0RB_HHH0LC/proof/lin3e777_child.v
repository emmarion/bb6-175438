From L3 Require Import d28_to_d44_partial e239_to_e506_start e27_to_xv8_fall e30_to_e40_chk e38_to_e772_index e39_to_w08_pow e732_to_v12_mid
 e774_to_xu8_good e775_law_to_law e775_to_w45_switch.
From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3s7_blk lin3e9_unit.
Import lin3d28_dd lin3s7_blk lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e774_tail lin3e9_inv lin3e35_kap.
Import lin3e774_residue lin3e774_clock lin3e772_res lin3e774_tail lin3e767_cross lin3e9_inv lin3e35_kap lin3e772_index lin3e40_w4 lin3e38_lvl
 lin3e775_drop lin3e525_tick lin3e775_base lin3e775_seed lin3e775_clock lin3e775_law lin3e777_clock lin3e777_path lin3e777_bill.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
Definition switchBand p x := 15*chargeAt p x<=472*scale p.
