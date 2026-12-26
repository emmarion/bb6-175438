From L3 Require lin3e308_factor lin3v20_tail4 lin3x03_ltwo.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e83_law lin3e227_relay lin3e308_gate lin3e308_test lin3e221_loop lin3e368_origin lin3e787_stop lin3h05_origin lin3h92_meter.
Local Open Scope Z_scope.
Lemma yq_succ ka i t : (2<=t)%nat -> 0<=4*Z.of_nat i-6-8*Z.of_nat (S t-2) -> 256 * Yq ka i (S t)=1021*Yq ka i t.
Proof.
 intros T E. unfold Yq. rewrite !lin3e83_law.p2_pow.
 replace (S t-2)%nat with (S (t-2)) in * by lia. rewrite Nat2Z.inj_succ in *. rewrite Z.pow_succ_r by lia.
 replace (4*Z.of_nat i-6-8*Z.of_nat (t-2)) with ((4*Z.of_nat i-6-8*Z.succ (Z.of_nat (t-2)))+8) by lia.
 rewrite Z.pow_add_r by lia. change (2^8) with 256. ring.
Qed.
Theorem line_two_full n :
 let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (7<=k)%nat -> (first_dateO true k<=Q)%nat ->
 0<y -> 5*y<2^pK k -> 1024*2^pK k<=3920640*y -> lin3x03_ltwo.twoBand n.
Proof.
 intros k Q y K FD Y A B. unfold lin3x03_ltwo.twoBand. fold k. fold Q.
 pose proof (lin3v20_tail4.large_line true n Q FD) as Lg. fold k in Lg.
 set (i:=nextEight (indexO true Q+8)) in *. set (t:=twoExtra (S (S (countO true Q)))) in *.
 assert (Ei:i=(17+8*(Q+2))%nat) by (unfold i,nextEight,indexO;cbn [origin];clear;lia).
 assert (Et:t=(2+2*(Q+2))%nat) by (unfold t,twoExtra,countO;cbn [origin];clear;lia).
 pose proof (four_valid _ _ _ Lg) as Vd.
 destruct (lin3e308_factor.four_amounts k i t ltac:(clear - K;lia) Lg) as (B1 & _).
 assert (U:amount k i t=y) by (rewrite Ei,Et;exact (meter_formulaL k (Q+2))).
 split;[|split].
 - rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite U. exact A.
 - rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite B1,U. clear - Y B. generalize dependent (2^pK k). intros. lia.
 - right. assert (S1:256 * Yq k i (S (2+t))=1021*Yq k i (2+t)).
   { apply yq_succ;[clear;lia|]. rewrite Ei,Et. clear. lia. }
   change (Yq k i (2+t)) with (amount k i t) in S1. rewrite U in S1. change (2+S t)%nat with (S (2+t)).
   revert S1 B. generalize (Yq k i (S (2+t))) (2^pK k). clear. intros. lia.
Qed.
