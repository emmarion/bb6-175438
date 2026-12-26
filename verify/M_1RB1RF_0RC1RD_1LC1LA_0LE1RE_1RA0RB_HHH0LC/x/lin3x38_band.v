From L3 Require lin3e221_loop lin3e227_relay lin3e308_factor lin3e308_gate lin3e308_test lin3e368_origin lin3e36_res lin3e787_stop lin3e83_law lin3h05_origin lin3h92_meter lin3h94_tail lin3v20_tail4 lin3x32_band lin3x38_three.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e36_res lin3e83_law lin3e227_relay lin3e308_gate lin3e308_test lin3e221_loop lin3e368_origin lin3e787_stop lin3h05_origin lin3h92_meter.
Local Open Scope Z_scope.
Local Opaque pK lin3e35_kap.P0K Yq lastTurnL.
Theorem line_three_price n :
 let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (7<=k)%nat -> (first_dateO true k<=Q)%nat -> 0<y -> 160*1021*y<2^pK k -> 2^pK k<=5*256*1021*y ->
 (2^pK k<=1280*256*y \/ 4*2^pK k<=15*256*1021*y) -> lin3x38_three.threeBand n.
Proof.
 intros k Q y K FD Y A B Hd. unfold lin3x38_three.threeBand. fold k. fold Q.
 pose proof (lin3v20_tail4.large_line true n Q FD) as Lg. fold k in Lg.
 assert (Ea:(lin3e36_res.i0K k+(lin3h94_tail.trailIndexO k true (S (S (pairsO true Q)))-2)=nextEight (indexO true Q+8)+2)%nat).
 { pose proof FD as L. apply correct_dateO in L.
   unfold lin3h94_tail.trailIndexO,pairBase,firstIndex,pairsO,nextEight,indexO,lin3e36_res.i0K in *.
   pose proof (Nat.Div0.mul_div_le k 2) as H. clear - L H K. cbn [origin] in *. lia. }
 rewrite Ea. clear Ea.
 set (i:=nextEight (indexO true Q+8)) in *. set (t:=twoExtra (S (S (countO true Q)))) in *.
 assert (Ei:i=(17+8*(Q+2))%nat) by (unfold i,nextEight,indexO;cbn [origin];clear;lia).
 assert (Et:t=(2+2*(Q+2))%nat) by (unfold t,twoExtra,countO;cbn [origin];clear;lia).
 pose proof (four_valid _ _ _ Lg) as Vd.
 destruct (lin3e308_factor.four_amounts k i t ltac:(clear - K;lia) Lg) as (B1 & C1 & _).
 assert (U:amount k i t=y) by (rewrite Ei,Et;exact (meter_formulaL k (Q+2))).
 split.
 - cbv beta iota zeta delta [stopSpec].
   rewrite !crossing_amount,merge_amount by (try (clear - K;lia);apply Vd;clear;lia).
   rewrite ?B1,?C1,U. clear - Y A B. generalize dependent (2^pK k). intros. lia.
 - assert (S1:Yq k (i+2) (2+t)=256*Yq k i (2+t)) by (apply lin3x32_band.yq_two;clear - Ei Et;lia).
   change (Yq k i (2+t)) with (amount k i t) in S1. rewrite U in S1. change (1+S t)%nat with (2+t)%nat.
   change (Yq k (i+2) (2+S t)) with (amount k (i+2) (S t)).
   destruct Hd as [Hd|Hd];[left|right];rewrite ?S1,?B1,?U;revert Hd;generalize y (2^pK k);clear;intros;lia.
Qed.
