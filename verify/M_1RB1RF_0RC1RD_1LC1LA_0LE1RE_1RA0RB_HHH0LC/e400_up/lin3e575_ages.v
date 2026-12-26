From L3 Require lin3e20_zone lin3e229_hit lin3e271_full lin3e38_lvl lin3e40_w4 lin3e514_deficit lin3e550_first lin3e562_fields lin3e565_tail lin3e566_law lin3e567_age lin3e567_class lin3e568_cut lin3e569_position lin3e570_block lin3e570_row lin3e570_slots lin3e573_land lin3e573_third lin3e574_hit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e229_hit lin3e271_full.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvl lin3e20_zone.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e550_first lin3e514_deficit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
From L3 Require Import lin3e20_zone.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e555_age.ageBase.
From L3 Require Import lin3e38_lvl lin3e514_deficit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageBase.
From L3 Require Import lin3e562_fields.
Local Open Scope nat_scope.
Local Transparent lin3e555_age.ageBase.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
From L3 Require Import lin3e514_deficit.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e562_history.lastAt train_cost lin3e288_reserve.save.
From L3 Require Import lin3e565_tail lin3e40_w4 lin3e566_law.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT.
From L3 Require Import lin3e567_class lin3e567_age lin3e565_tail lin3e568_cut lin3e562_fields lin3e570_row.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque train_cost lin3e288_reserve.save lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
From L3 Require Import lin3e570_slots lin3e570_block lin3e566_law lin3e573_land lin3e569_position lin3e573_third lin3e574_hit.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition highPrice k := rowPrice (highD k) (thirdValue k 0).
Lemma high_age k x h :
 60<=k -> firstPrice k x -> h<thirdLength x ->
 highPrice k h=diagonalAge k (3+2*(h-h/2)) (1+2*(h-h/2)) (h/2).
Proof.
 intros K X H. rewrite <-(marker_age k x h (h/2) K X H ltac:(pose proof (Nat.Div0.mul_div_le h 2);lia)).
 rewrite <-(third_at k x h _ K X H). reflexivity.
Qed.
Lemma shared_age k x h :
 60<=k -> firstPrice k x -> h+3<thirdLength x -> h mod 4=1 ->
 exists a b j,(8<=2+2*a /\ b<=2+2*a /\ 4*j<=2+2*a) /\
 highPrice k (S h)=diagonalAge k a b j /\
 highPrice k (S (S h))=diagonalAge k (a+2) (b+2) j.
Proof.
 intros K X H J. destruct (slot_offsets h J) as (E & F & _).
 rewrite (high_age k x (S h) K X ltac:(lia)),(high_age k x (S (S h)) K X ltac:(lia)).
 rewrite <-F,E. set (j:=S h/2).
 exists (3+2*(S h-j)),(1+2*(S h-j)),j.
 pose proof (Nat.Div0.mul_div_le (S h) 2) as B. fold j in B.
 split;[lia|]. split;[reflexivity|].
 replace (3+2*(S (S h)-j)) with (3+2*(S h-j)+2) by lia.
 replace (1+2*(S (S h)-j)) with (1+2*(S h-j)+2) by lia. reflexivity.
Qed.
Lemma high_closed k x y h :
 60<=k -> firstPrice k x -> firstThird k x y -> h+3<y ->
 highHit k h=hitY (Pnx (upstairs k)) (highPrice k (S h)) (highPrice k (S (S h))) (highPrice k (h+3)).
Proof.
 intros K X Y H.
 assert (A:forall u,u<y -> (0<=highPrice k u)%Z).
 { intros u J. exact (proj1 (price_bounds _ _ _ (proj2 (actual_fund k x y u K X Y ltac:(lia)) J))). }
 unfold highHit,hitAt,feeAt. fold (highPrice k). rewrite (train_price (highD k) _ _ (lvg4_K k ltac:(lia))
   (A (S h) ltac:(lia)) (A (S (S h)) ltac:(lia))).
 exact (hit_closed _ (highPrice k (S h)) (highPrice k (S (S h))) (highPrice k (h+3)) (regPL k 3 ltac:(lia))).
Qed.
