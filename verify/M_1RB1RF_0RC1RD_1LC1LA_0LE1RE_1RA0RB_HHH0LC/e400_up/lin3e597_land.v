From L3 Require lin3e20_zone lin3e229_hit lin3e271_full lin3e273_local lin3e273_merge lin3e38_lvl lin3e40_w4 lin3e41_fin lin3e42_fast lin3e514_deficit lin3e550_first lin3e562_fields lin3e565_tail lin3e566_law lin3e567_class lin3e570_block lin3e570_slots lin3e573_land lin3e574_hit lin3e575_ages lin3e575_fit lin3e575_gate lin3e575_land lin3e597_cut lin3e597_frozen lin3e597_fund lin3e597_order lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e93_sweep lin3e229_hit lin3e271_full lin3e42_fast lin3e20_zone lin3e38_lvl lin3e273_local lin3e550_first lin3e41_fin lin3e514_deficit lin3e273_merge lin3e562_fields lin3e565_tail lin3e40_w4 lin3e566_law lin3e567_class lin3e570_slots lin3e570_block lin3e573_land lin3e574_hit lin3e575_gate lin3e575_fit lin3e575_land lin3e575_ages lin3e597_order lin3e597_cut lin3e597_fund lin3e597_frozen.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice lin3e554_guard.upperValue lin3e555_age.ageValue lin3e230_cost.thirdGap lin3e257_div.bill lin3e227_upper.tollL lin3e562_history.lastAt train_cost lin3e288_reserve.save lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT.
Lemma regular_age4 k x h :
 7<=k -> firstPrice k x -> h<thirdLength x ->
 highPrice k h=diagonalAge k (3+2*(h-h/2)) (1+2*(h-h/2)) (h/2).
Proof.
 intros K X H. rewrite <-(age_regular k x h (h/2) ltac:(lia) X H ltac:(pose proof (Nat.Div0.mul_div_le h 2);lia)).
 rewrite <-(at_regular k x h _ ltac:(lia) X H). reflexivity.
Qed.
Lemma regular_shared4 k x h :
 7<=k -> firstPrice k x -> h+3<thirdLength x -> h mod 4=1 ->
 exists a b j,(8<=2+2*a /\ b<=2+2*a /\ 4*j<=2+2*a) /\
 highPrice k (S h)=diagonalAge k a b j /\
 highPrice k (S (S h))=diagonalAge k (a+2) (b+2) j.
Proof.
 intros K X H J. destruct (slot_offsets h J) as (E & F & _).
 rewrite (regular_age4 k x (S h) K X ltac:(lia)),(regular_age4 k x (S (S h)) K X ltac:(lia)).
 rewrite <-F,E. set (j:=S h/2).
 exists (3+2*(S h-j)),(1+2*(S h-j)),j.
 pose proof (Nat.Div0.mul_div_le (S h) 2) as B. fold j in B.
 split;[lia|]. split;[reflexivity|].
 replace (3+2*(S (S h)-j)) with (3+2*(S h-j)+2) by lia.
 replace (1+2*(S (S h)-j)) with (1+2*(S h-j)+2) by lia. reflexivity.
Qed.
Lemma regular_closed4 k x y h :
 7<=k -> firstPrice k x -> thirdLimit k x y -> h+3<y ->
 highHit k h=hitY (Pnx (upstairs k)) (highPrice k (S h)) (highPrice k (S (S h))) (highPrice k (h+3)).
Proof.
 intros K X Y H. pose proof (proj1 (proj2 Y)) as Range.
 assert (A:forall u,u<y -> (0<=highPrice k u)%Z).
 { intros u J. exact (proj1 (price_bounds _ _ _ (proj2 (fund_regular k x y u ltac:(lia) X Y ltac:(lia)) J))). }
 unfold highHit,hitAt,feeAt. fold (highPrice k). rewrite (train_price (highD k) _ _ (lvg4_K k ltac:(lia))
   (A (S h) ltac:(lia)) (A (S (S h)) ltac:(lia))).
 exact (hit_closed _ (highPrice k (S h)) (highPrice k (S (S h))) (highPrice k (h+3)) (regPL k 3 ltac:(lia))).
Qed.
Lemma regular_bounds4 k x y h :
 7<=k -> firstPrice k x -> thirdLimit k x y -> h+3<y ->
 (0<=highHit k h /\ 4*highHit k h<=p4 (size4 k))%Z.
Proof.
 intros K X Y H. pose proof (proj1 (proj2 Y)) as Range.
 exact (row_hit (highD k) (thirdValue k 0) h (regA_PL k 3 ltac:(lia))
   (proj2 (band_regular k x ltac:(lia) X)) (fun u U=>proj2 (fund_regular k x y u ltac:(lia) X Y ltac:(lia)) ltac:(lia))).
Qed.
Theorem regular_frozen4 k x y h :
 7<=k -> firstPrice k x -> thirdLimit k x y -> h+3<y -> h mod 4=1 ->
 acceptsFrozen (size4 k) (highHit k h).
Proof.
 intros K X Y H U. pose proof (proj1 (proj2 Y)) as L.
 pose proof (proj1 (regular_bounds4 k x y h K X Y H)) as G.
 rewrite (regular_closed4 k x y h K X Y H) in G |- *.
 destruct (regular_shared4 k x h K X ltac:(lia) U) as (a & b & j & J & A & B).
 rewrite A,B in G |- *. exact (regular_frozen k a b j (highPrice k (h+3)) K J G).
Qed.
Theorem regular_landing4 k x y h :
 7<=k -> firstPrice k x -> thirdLimit k x y -> h+3<y -> h mod 4=1 ->
 exists w, lin3e273_local.landing (d4K k w w 0) (highPrice k (h+3)) (highFee k h).
Proof.
 intros K X Y H U.
 destruct (regular_bounds4 k x y h K X Y H) as [A B].
 destruct (regular_frozen4 k x y h K X Y H U) as [w W].
 exists w. split;[exact A|]. split.
 - change (2*highHit k h<=5*4^Z.of_nat (size4 k))%Z. rewrite p4_eq in B. lia.
 - unfold gate. apply Bool.orb_true_iff. right. exact W.
Qed.
