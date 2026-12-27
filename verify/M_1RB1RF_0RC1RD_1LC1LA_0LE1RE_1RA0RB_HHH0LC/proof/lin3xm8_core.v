From L3 Require Import b2_to_e25_far2 c3_to_d28_climb e105_to_e107_skel e105_to_e707_train e111_to_e612_bound e12_to_e17_bval e17_to_f74_low
 e184_to_e227_upper e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie e213_to_e220_choice e259_to_i38_budget e331_pack_to_pack e33_to_e115_p10
 e395_to_e761_measure e450_to_xi2_site e477_to_f03_head e51_to_e93_frz e708_to_e709_stage e708_to_x04_series e714_to_x04_gap e734_to_x03_tape
 e741_to_v11_wordall e74_to_e196_spill e758_to_i03_fold e83_to_e89_tokj e84_to_e714_step e84_to_zq_form f11_to_f80_f12_child f14_to_v04_gain
 f14_to_v16_word f15_to_w59_price h94_to_x28_fser i05_to_w59_pinchs v16_to_xt6_lser v21_cthree_to_cthree.
From BusyCoq Require TM.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules.
Import lin3r_rules lin3b2_rle lin3d25_train.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e108_l1s lin3e368_origin lin3e36_res lin3e35_kap lin3e705_end lin3e213_train lin3e93_sweep.
Import lin3e712_rest lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e213_pair lin3e222_pair lin3e223_token lin3e223_cycle lin3e368_origin lin3e36_res
 lin3e83_law lin3e35_kap lin3e700_space lin3e91_chain lin3f01_enter lin3e699_guard lin3e705_end lin3e331_unit lin3e707_train lin3f10_guard
 lin3e213_train lin3e216_room lin3e123_tg lin3f14_child lin3f10_stage lin3e709_stage lin3e709_walk lin3e714_reserve lin3e707_token lin3e707_cost
 lin3e223_place lin3e20_zone lin3h96_series lin3h94_fold lin3h96_walk lin3i03_meter lin3i03_walk lin3i03_fold lin3i03_lead lin3i39_walk lin3e17_law
 lin3e93_sweep lin3f14_gap lin3f15_child lin3f16_price lin3f12_gap lin3f13_dead lin3f01_site lin3e787_stop lin3v09_site lin3v21_tight lin3v21_fser
 lin3v21_walk.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
(* The gap that is left behind a lean unit in the closing gap: its size and its residue mod 4 (lean_gap_left). No route, turn number or trail enters. *)

Lemma lean_gap_left k i t : 3<=k -> (p4 (P0K k)<=Z.of_N (leanGap k i t (L6K k)))%Z -> (14<tokJ k (i+2) (t+2))%Z ->
 (Z.of_N (leanGap k i t (L6K k))<=Z.of_N (L6K k))%Z /\ lin3e105_skel.rN (leanGap k i t (L6K k))=2.
Proof.
 intros K Lr T14. destruct (last_gap k K) as (_ & Gr). destruct (large_scale k K) as (Big & B1 & B2).
 assert (Pg:(0<Z.of_N (leanGap k i t (L6K k)))%Z) by lia.
 unfold leanGap in Pg |- *.
 pose proof (Z.mul_div_le (tokJ k (i+2) (t+2)-14) 3 ltac:(lia)) as Dv.
 assert (D0':(0<=(tokJ k (i+2) (t+2)-14)/3)%Z) by (apply Z.div_pos;lia).
 split;[lia|]. rewrite gap_res by lia. exact Gr.
Qed.
