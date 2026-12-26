From L3 Require lin3e221_loop lin3e227_relay lin3e27_geo lin3e308_factor lin3e308_gate lin3e308_test lin3e368_origin lin3e36_res lin3e787_stop lin3e83_law lin3h05_origin lin3h92_meter lin3h94_tail lin3v20_lfour lin3v20_tail4 lin3w08_turn.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e36_res lin3e83_law lin3e227_relay lin3e308_gate lin3e308_test lin3e221_loop lin3e368_origin lin3e787_stop lin3h05_origin lin3h92_meter.
Local Open Scope Z_scope.
Local Opaque pK lin3e35_kap.P0K Yq Z.pow lastTurnL.
Lemma yq_line k i j a b y : (0<=4*Z.of_nat i-6-8*Z.of_nat (j-2)) ->
 Z.of_nat (j-2)=2+a+2*b -> 4*Z.of_nat i-6-8*Z.of_nat (j-2)=46+y+16*b -> 0<=a -> 0<=b -> 0<=y ->
 Yq k i j=1021^a*2^y*(Yq k 17 4*lam2^b).
Proof.
 intros P E1 E2 A B Y. Local Transparent Yq. unfold Yq. Local Opaque Yq.
 rewrite !p2_pow,E1. rewrite E1 in E2. rewrite E2.
 change (Z.of_nat (4-2)) with 2. change (4*Z.of_nat 17-6-8*2) with 46. change lam2 with (1021^2*2^16).
 rewrite (Z.pow_mul_l (1021^2) (2^16)),!Z.pow_add_r by lia. rewrite (Z.pow_mul_r 1021 2),(Z.pow_mul_r 2 16) by lia. ring.
Qed.
Theorem line_four_band n :
 let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (7<=k)%nat -> (first_dateO true k<=Q)%nat ->
 0<y -> 5*256*1021*y<2^pK k -> 2^pK k<=5*1021*256*1021*y -> 4*2^pK k<=3840*1021*1021*y ->
 lin3v20_lfour.fourBand n.
Proof.
 intros k Q y K FD Y A B F. unfold lin3v20_lfour.fourBand. fold k. fold Q.
 pose proof (lin3v20_tail4.large_line true n Q FD) as Lg. fold k in Lg.
 set (i:=nextEight (indexO true Q+8)) in *. set (t:=twoExtra (S (S (countO true Q)))) in *.
 assert (Ei:i=(17+8*(Q+2))%nat) by (unfold i,nextEight,indexO;cbn [origin];clear;lia).
 assert (Et:t=(2+2*(Q+2))%nat) by (unfold t,twoExtra,countO;cbn [origin];clear;lia).
 pose proof (four_valid _ _ _ Lg) as V.
 destruct (lin3e308_factor.four_amounts k i t ltac:(clear - K;lia) Lg) as (B1 & C1 & D1 & _).
 assert (U:amount k i t=y) by (rewrite Ei,Et;exact (meter_formulaL k (Q+2))).
 split.
 - unfold stopSpec. cbv zeta.
   rewrite !crossing_amount,merge_amount by (try (clear - K;lia);apply V;clear;lia).
   rewrite C1,B1,D1,U. clear - Y A B. generalize dependent (2^pK k). intros. lia.
 - right.
   assert (Yf:Yq k (lin3v20_lfour.fourI n) (2+lin3v20_lfour.fourT n)=1021^2*2^0*(Yq k 17 4*lam2^Z.of_nat (Q+2))).
   { assert (I:lin3v20_lfour.fourI n=(37+8*Q)%nat).
     { unfold lin3v20_lfour.fourI,lin3v20_lfour.fourH,lin3h94_tail.trailIndexO,pairBase,firstIndex,pairsO. fold k. fold Q.
       cbn [origin]. apply correct_dateO in FD. cbn [origin] in FD.
       assert (Hk:(i0K k<=k)%nat) by (unfold i0K;pose proof (Nat.div_mod k 2 ltac:(lia));clear - K H;lia).
       fold k in FD. revert FD Hk. generalize (i0K k). clear. intros. lia. }
     assert (T:lin3v20_lfour.fourT n=(8+2*Q)%nat).
     { unfold lin3v20_lfour.fourT. fold k. fold Q. unfold twoExtra,countO. cbn [origin]. clear. lia. }
     rewrite I,T. apply yq_line;clear;lia. }
   rewrite Yf. fold (measuredL k Q). fold y. change (1021^2*2^0) with (1021*1021). rewrite !Z.mul_assoc. exact F.
Qed.
Theorem four_band17 : lin3v20_lfour.fourBand 13.
Proof.
 destruct lin3w08_turn.meter17 as (P & A & B & _ & F).
 rewrite <-lin3w08_turn.last17 in P,A,B,F.
 assert (A':5*256*1021*measuredL 17 (lastTurnL 17)<2^pK 17).
 { revert P A. generalize (measuredL 17 (lastTurnL 17)),(2^pK 17). clear. intros. lia. }
 apply (line_four_band 13).
 - repeat constructor.
 - change (first_dateO true (level 13)) with 0%nat. apply Nat.le_0_l.
 - exact P.
 - exact A'.
 - exact B.
 - exact F.
Qed.
