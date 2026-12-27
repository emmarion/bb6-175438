From L3 Require Import b2_to_e25_far2 c3_to_d28_climb e105_to_e107_skel e105_to_e707_train e126_to_e402_gate e12_to_e17_bval e17_to_f74_low
 e184_to_e227_upper e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie e331_pack_to_pack e33_to_e115_p10 e395_to_e761_measure e477_to_f03_head
 e708_to_x04_series e714_to_x04_gap e741_to_v11_wordall e74_to_e196_spill e758_to_i03_fold e77_to_perf_ta e84_to_e714_step e84_to_zq_form
 f11_to_f80_f12_child f14_to_v07_marg h94_to_x28_fser m1_to_m2_reent v07_to_xb8_zeron.
(* the last fold over the trail, its hidden top token, the gap of the short merge and the frozen word; last turn of either parity *)
From BusyCoq Require BB62 Helper TM.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules.
Import lin3r_rules lin3b2_rle lin3m2_ahalf.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e108_l1s lin3e368_origin lin3e36_res lin3e35_kap lin3e213_train lin3e51_wakef lin3e93_sweep lin3h94_tail.
Import lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e368_origin lin3e36_res lin3e35_kap lin3e96_ind lin3e331_unit lin3e707_train lin3f10_guard
 lin3f11_walk lin3e213_train lin3e216_room lin3f14_child lin3e709_walk lin3e714_reserve lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone
 lin3h96_series lin3i03_walk lin3i39_walk lin3e51_wakef lin3e17_law lin3e93_sweep lin3e126_foldz lin3v07_marg lin3i03_fold lin3i03_lead lin3i03_meter
 lin3h94_tail lin3h94_fold.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Definition endPar (b:bool) := if b then 9 else 10.
