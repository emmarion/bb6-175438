From L3 Require lin3e221_loop lin3e227_relay lin3e308_gate lin3e308_test lin3e368_origin lin3e36_res lin3e787_stop lin3e83_law lin3h05_origin lin3h92_meter lin3h94_tail lin3v20_tail4 lin3x32_one.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e36_res lin3e83_law lin3e227_relay lin3e308_gate lin3e308_test lin3e221_loop lin3e368_origin lin3e787_stop lin3h05_origin lin3h92_meter.
Local Open Scope Z_scope.
Local Opaque pK lin3e35_kap.P0K Yq lastTurnL.
Lemma yq_two k i t : 0<=4*Z.of_nat i-6-8*Z.of_nat (t-2) -> Yq k (i+2) t=256*Yq k i t.
Proof.
 intro E. Local Transparent Yq. unfold Yq. Local Opaque Yq. rewrite !lin3e83_law.p2_pow.
 replace (4*Z.of_nat (i+2)-6-8*Z.of_nat (t-2)) with ((4*Z.of_nat i-6-8*Z.of_nat (t-2))+8) by lia.
 rewrite Z.pow_add_r by lia. change (2^8) with 256. ring.
Qed.
Theorem line_one_band n :
 let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (7<=k)%nat -> (first_dateO true k<=Q)%nat -> 0<y -> 4*2^pK k<=15*y -> lin3x32_one.oneBand n.
Proof.
 intros k Q y K FD Y B. unfold lin3x32_one.oneBand. fold k. fold Q.
 pose proof (lin3v20_tail4.large_line true n Q FD) as Lg. fold k in Lg.
 assert (Ea:(lin3e36_res.i0K k+(lin3h94_tail.trailIndexO k true (pairsO true Q)-2)+2=nextEight (indexO true Q+8))%nat).
 { pose proof FD as L. apply correct_dateO in L.
   unfold lin3h94_tail.trailIndexO,pairBase,firstIndex,pairsO,nextEight,indexO,lin3e36_res.i0K in *.
   pose proof (Nat.Div0.mul_div_le k 2) as H. clear - L H K. cbn [origin] in *. lia. }
 set (ii:=(lin3e36_res.i0K k+(lin3h94_tail.trailIndexO k true (pairsO true Q)-2))%nat) in *.
 set (i:=nextEight (indexO true Q+8)) in *. set (t:=twoExtra (S (S (countO true Q)))) in *.
 assert (Ei:i=(17+8*(Q+2))%nat) by (unfold i,nextEight,indexO;cbn [origin];clear;lia).
 assert (Et:t=(2+2*(Q+2))%nat) by (unfold t,twoExtra,countO;cbn [origin];clear;lia).
 pose proof (four_valid _ _ _ Lg) as Vd.
 assert (U:amount k i t=y) by (rewrite Ei,Et;exact (meter_formulaL k (Q+2))).
 split.
 - rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite U. clear - Y B. generalize dependent (2^pK k). intros. lia.
 - assert (S1:Yq k i (2+t)=256*Yq k ii (2+t)).
   { rewrite <-Ea. apply yq_two. clear - Ea Ei Et. lia. }
   change (Yq k i (2+t)) with (amount k i t) in S1. rewrite U in S1.
   revert S1 B. generalize (Yq k ii (2+t)) (2^pK k). clear. intros. lia.
Qed.
