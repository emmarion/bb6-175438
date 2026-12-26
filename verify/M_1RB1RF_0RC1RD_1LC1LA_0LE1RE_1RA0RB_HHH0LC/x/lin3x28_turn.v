From L3 Require lin3e221_loop lin3e227_relay lin3e27_geo lin3e308_factor lin3e308_gate lin3e308_test lin3e368_origin lin3e787_stop lin3e83_law lin3h05_origin lin3h92_meter lin3v20_tail4 lin3w08_flag lin3x28_full.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e83_law lin3e227_relay lin3e308_gate lin3e308_test lin3e221_loop lin3e368_origin lin3e787_stop lin3h05_origin lin3h92_meter.
Local Open Scope Z_scope.
Local Opaque pK lin3e35_kap.P0K Yq lastTurnL.
Theorem line_two_fullN n :
 let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (7<=k)%nat -> (first_dateO true k<=Q)%nat ->
 0<y -> 75*(1021*y)<11*2^pK k -> 2^pK k<=160*(1021*y) -> lin3x28_full.twoFull n.
Proof.
 intros k Q y K FD Y A B. unfold lin3x28_full.twoFull. fold k. fold Q.
 pose proof (lin3v20_tail4.large_line true n Q FD) as Lg. fold k in Lg.
 set (i:=nextEight (indexO true Q+8)) in *. set (t:=twoExtra (S (S (countO true Q)))) in *.
 assert (Ei:i=(17+8*(Q+2))%nat) by (unfold i,nextEight,indexO;cbn [origin];clear;lia).
 assert (Et:t=(2+2*(Q+2))%nat) by (unfold t,twoExtra,countO;cbn [origin];clear;lia).
 pose proof (four_valid _ _ _ Lg) as Vd.
 destruct (lin3e308_factor.four_amounts k i t ltac:(clear - K;lia) Lg) as (B1 & _).
 assert (U:amount k i t=y) by (rewrite Ei,Et;exact (meter_formulaL k (Q+2))).
 split;[|split;[|]].
 - rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite U. clear - Y A. generalize dependent (2^pK k). intros. lia.
 - rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite B1,U. clear - Y A. generalize dependent (2^pK k). intros. lia.
 - assert (Yf:Yq k (i+2) (2+S t)=1021^1*2^0*(Yq k 17 4*lam2^Z.of_nat (Q+2))).
   { rewrite Ei,Et. apply lin3w08_flag.yq_line;clear;lia. }
   rewrite Yf. fold (measuredL k Q). fold y. change (1021^1*2^0) with 1021. split;[exact A|exact B].
Qed.
Local Transparent pK lin3e35_kap.P0K Yq lastTurnL.
