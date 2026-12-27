From L3 Require Import e110_to_h08_path e17_to_f74_low e184_to_e227_upper e224_to_e483_uniform e229_to_e302_slope e232_to_e493_land
 e235_to_e538_residue e239_to_e506_start e246_to_i25_sizes e30_to_e40_chk e313_to_e593_input e343_to_e695_law e39_to_w08_pow e491_to_e706_join
 e499_to_e512_hit e522_to_e566_weight e547_to_h17_limit e549_to_i12_two e569_to_e597_land.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e229_hit.
Import lin3e229_hit lin3e271_full lin3e20_zone lin3e38_lvl lin3e550_first lin3e514_deficit lin3e40_w4 lin3e570_slots lin3e570_block lin3e573_land
 lin3e574_hit lin3e575_ages lin3e597_cut lin3e597_fund.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e554_guard.upperValue lin3e555_age.ageValue
 lin3e230_cost.thirdGap lin3e257_div.bill lin3e227_upper.tollL lin3e562_history.lastAt train_cost lin3e288_reserve.save lin3e252_amount.budget4
 lin3e39_inst.lamT lin3e39_inst.kapT.
Lemma last_closed k x y h :
 6<=k -> firstPrice k x -> thirdLimit k x y -> h+3=y ->
 highHit k h=hitY (Pnx (upstairs k)) (highPrice k (S h)) (highPrice k (S (S h))) (highPrice k (h+3)).
Proof.
 intros K X Y H. pose proof (proj1 (proj2 Y)) as Range.
 assert (A:forall u,u<y -> (0<=highPrice k u)%Z).
 { intros u J. exact (proj1 (price_bounds _ _ _ (proj2 (fund_regular k x y u ltac:(lia) X Y ltac:(lia)) J))). }
 unfold highHit,hitAt,feeAt. fold (highPrice k). rewrite (train_price (highD k) _ _ (lvg4_K k ltac:(lia))
   (A (S h) ltac:(lia)) (A (S (S h)) ltac:(lia))).
 exact (hit_closed _ (highPrice k (S h)) (highPrice k (S (S h))) (highPrice k (h+3)) (regPL k 3 ltac:(lia))).
Qed.
