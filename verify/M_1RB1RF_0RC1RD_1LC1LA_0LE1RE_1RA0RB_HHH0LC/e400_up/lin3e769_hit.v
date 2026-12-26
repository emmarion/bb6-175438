From L3 Require lin3e20_zone lin3e288_class lin3e38_lvl lin3e40_w4 lin3e41_fin lin3e41_tow lin3e514_deficit lin3e550_first lin3e565_tail lin3e566_law lin3e570_block lin3e570_row lin3e574_hit lin3e575_ages lin3e575_fit lin3e575_gate lin3e575_land lin3e597_cut lin3e597_frozen lin3e597_fund lin3e597_land lin3e767_shift lin3e768_hit lin3e769_band lin3e769_ready.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e38_lvl lin3e550_first lin3e41_fin lin3e514_deficit lin3e565_tail lin3e40_w4 lin3e566_law lin3e570_block lin3e574_hit lin3e575_gate lin3e575_fit lin3e575_land lin3e575_ages lin3e597_cut lin3e597_fund lin3e597_frozen.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice lin3e554_guard.upperValue lin3e555_age.ageValue lin3e230_cost.thirdGap lin3e257_div.bill lin3e227_upper.tollL lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT.
From L3 Require Import lin3e570_row lin3e41_fin lin3e41_tow lin3e597_land lin3e288_class lin3e767_shift lin3e768_hit lin3e769_band lin3e769_ready.
Local Open Scope nat_scope.
Theorem shift_ready k x y h :
 7<=k -> firstPrice k x -> thirdLimit k x y ->
 h+3=y -> y<thirdLength x -> h mod 4=1 ->
 shiftedPrice (Pnx (upstairs k)) (highPrice k (h+3)) ->
 slotReady (Pnx (upstairs k)) (highPrice k (h+3)) (highFee k h).
Proof.
 intros K X Y H J U Band.
 assert (A:forall u,u<y -> (0<=highPrice k u /\ 4*highPrice k u<=4^Z.of_nat (Pnx (upstairs k)))%Z).
 { intros u T. destruct (price_bounds _ _ _ (proj2 (fund_regular k x y u ltac:(lia) X Y ltac:(lia)) T))
     as [F B]. split;[exact F|].
   pose proof (max_width (d4K k 0 0 0) (lvg4_K k ltac:(lia))) as M.
   change (4*rowPrice (d4K k 0 0 0) (thirdValue k 0) u<=4^Z.of_nat (dP (d4K k 0 0 0)))%Z. lia. }
 destruct (A (S h) ltac:(lia)) as [F1 U1].
 destruct (A (S (S h)) ltac:(lia)) as [F2 U2].
 pose proof (shift_room (Pnx (upstairs k)) _ _ _ (regPL k 3 ltac:(lia)) F1 U1 F2 U2 Band) as G.
 rewrite <-(last_closed k x y h K X Y H) in G.
 destruct G as [L B].
 assert (W:acceptsFrozen (size4 k) (highHit k h)).
 { rewrite (last_closed k x y h K X Y H) in L |- *.
   destruct (regular_shared4 k x h K X ltac:(lia) U) as (a & b & j & J0 & V & T).
   rewrite V,T in L |- *. exact (regular_frozen k a b j (highPrice k (h+3)) K J0 L). }
 exact (room_ready (size4 k) (highHit k h) L B W).
Qed.
