From L3 Require lin3e221_blocks lin3e221_loop lin3e227_relay lin3e308_gate lin3e308_test lin3e368_origin lin3e787_stop lin3e83_law lin3h05_origin lin3h92_meter lin3v20_tail4.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e83_law lin3e227_relay lin3e308_gate lin3e308_test lin3e221_loop lin3e368_origin lin3e787_stop lin3h05_origin lin3h92_meter.
Local Open Scope Z_scope.
Local Opaque pK lin3e35_kap.P0K Yq lastTurnL.
Theorem line_one_refused n :
 let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (7<=k)%nat -> (first_dateO true k<=Q)%nat -> 2^pK k<=5*y ->
 ~lin3e221_blocks.enables k (nextEight (indexO true Q+8)) (twoExtra (S (S (countO true Q)))).
Proof.
 intros k Q y K FD B.
 pose proof (lin3v20_tail4.large_line true n Q FD) as Lg. fold k in Lg.
 set (i:=nextEight (indexO true Q+8)) in *. set (t:=twoExtra (S (S (countO true Q)))) in *.
 assert (Ei:i=(17+8*(Q+2))%nat) by (unfold i,nextEight,indexO;cbn [origin];clear;lia).
 assert (Et:t=(2+2*(Q+2))%nat) by (unfold t,twoExtra,countO;cbn [origin];clear;lia).
 pose proof (four_valid _ _ _ Lg) as Vd.
 assert (U:amount k i t=y) by (rewrite Ei,Et;exact (meter_formulaL k (Q+2))).
 rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite U. clear - B. generalize dependent (2^pK k). intros. lia.
Qed.
