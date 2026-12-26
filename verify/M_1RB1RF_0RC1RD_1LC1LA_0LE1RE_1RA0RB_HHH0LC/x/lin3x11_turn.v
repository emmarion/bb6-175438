From L3 Require lin3e221_loop lin3e227_relay lin3e27_geo lin3e308_factor lin3e308_gate lin3e308_test lin3e368_origin lin3e787_stop lin3e83_law lin3e92_crossz lin3h05_origin lin3h92_meter lin3v20_tail4 lin3w08_flag lin3w08_pow lin3w08_turn lin3x07_short.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e83_law lin3e227_relay lin3e308_gate lin3e308_test lin3e221_loop lin3e368_origin lin3e787_stop lin3h05_origin lin3h92_meter.
Local Open Scope Z_scope.
Local Opaque pK lin3e35_kap.P0K Yq Z.pow lastTurnL.
Theorem line_two_short n :
 let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (7<=k)%nat -> (first_dateO true k<=Q)%nat ->
 0<y -> 601*(1021*y)<=103*2^pK k -> 3*2^pK k<20*(1021*y) ->
 lin3x07_short.twoShort n.
Proof.
 intros k Q y K FD Y A B. unfold lin3x07_short.twoShort. fold k. fold Q.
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
Definition q21 : nat := Z.to_nat 936841322246.
Lemma q21_val : Z.of_nat q21=936841322246.
Proof. unfold q21. apply Z2Nat.id. discriminate. Qed.
Local Opaque q21.
Lemma scale21 : pK 21=33718356585127.
Proof. rewrite lin3e92_crossz.pK_l. vm_compute. reflexivity. Qed.
Lemma y21_val : Yq 21 17 4=14314643326784614859169330056839299072.
Proof. vm_compute. reflexivity. Qed.
Lemma y21_pos : 0<Yq 21 17 4.
Proof. vm_compute. reflexivity. Qed.
Lemma meas21 : measuredL 21 q21=lam2^936841322248*14314643326784614859169330056839299072.
Proof.
 unfold measuredL. rewrite y21_val.
 replace (Z.of_nat (q21+2)) with 936841322248 by (rewrite Nat2Z.inj_add,q21_val;reflexivity). apply Z.mul_comm.
Qed.
Lemma band_up21 : lam2^936841322248*(601*1021*14314643326784614859169330056839299072)<=103*2^33718356585127.
Proof.
 apply (lin3w08_pow.le_bounds _ _ (lin3w08_pow.mulU (lin3w08_pow.powU (lin3w08_pow.lamU 0) 936841322248) (lin3w08_pow.upN (601*1021*14314643326784614859169330056839299072,0)))
   (lin3w08_pow.mulD (lin3w08_pow.dnN (103,0)) (1,33718356585127))).
 - apply lin3w08_pow.mulU_ok;[apply Z.pow_nonneg;vm_compute;discriminate|vm_compute;discriminate|apply lin3w08_pow.powU_ok;[vm_compute;discriminate|exact lin3w08_turn.lam2_up]|apply lin3w08_pow.UB_const;vm_compute;discriminate].
 - apply lin3w08_pow.mulD_ok;[apply lin3w08_pow.LB_const;vm_compute;discriminate|apply lin3w08_pow.LB_two;vm_compute;discriminate].
 - vm_compute. reflexivity.
Qed.
Lemma band_dn21 : (3*2^10+1)*2^33718356585127<=lam2^936841322248*(20*2^10*1021*14314643326784614859169330056839299072).
Proof.
 apply (lin3w08_pow.le_bounds _ _ (lin3w08_pow.mulU (lin3w08_pow.upN (3*2^10+1,0)) (1,33718356585127))
   (lin3w08_pow.mulD (lin3w08_pow.powD (lin3w08_pow.lamD 0) 936841322248) (lin3w08_pow.dnN (20*2^10*1021*14314643326784614859169330056839299072,0)))).
 - apply lin3w08_pow.mulU_ok;[vm_compute;discriminate|apply Z.pow_nonneg;lia|apply lin3w08_pow.UB_const;vm_compute;discriminate|apply lin3w08_pow.UB_two;vm_compute;discriminate].
 - apply lin3w08_pow.mulD_ok;[apply lin3w08_pow.powD_ok;exact lin3w08_turn.lam2_dn|apply lin3w08_pow.LB_const;vm_compute;discriminate].
 - vm_compute. reflexivity.
Qed.
Theorem meter21 : let y:=measuredL 21 q21 in 0<y /\ 601*(1021*y)<=103*2^pK 21 /\ 3*2^pK 21<20*(1021*y).
Proof.
 cbv zeta. rewrite meas21,scale21. pose proof band_up21 as A. pose proof band_dn21 as B.
 set (w:=lam2^936841322248) in *. set (p:=2^33718356585127) in *. set (c:=14314643326784614859169330056839299072) in *.
 assert (P:0<p) by (unfold p;clear;apply Z.pow_pos_nonneg;[reflexivity|vm_compute;discriminate]).
 clearbody p w c. change (2^10) with 1024 in B.
 replace (w*(601*1021*c)) with (613621*(w*c)) in A by ring. replace (w*(20*1024*1021*c)) with (20910080*(w*c)) in B by ring.
 revert A B. generalize (w*c). clear - P. intros. lia.
Qed.
Lemma range21 : 0<Z.of_nat q21<pK 21.
Proof. rewrite q21_val,scale21. split;reflexivity. Qed.
Theorem last21 : lastTurnL 21=q21.
Proof.
 destruct meter21 as (P & A & B).
 apply lin3w08_turn.line_band;[exact y21_pos|exact range21| |].
 - unfold chargeL. revert P B. generalize (measuredL 21 q21),(2^pK 21). clear. intros. lia.
 - unfold chargeL. rewrite lin3w08_turn.lam2_num. revert P A. generalize (measuredL 21 q21),(2^pK 21). clear. intros. lia.
Qed.
Theorem two_short21 : lin3x07_short.twoShort 17.
Proof.
 destruct meter21 as (P & A & B). rewrite <-last21 in P,A,B.
 apply (line_two_short 17).
 - apply Nat.leb_le. reflexivity.
 - change (first_dateO true (level 17)) with (first_dateO true 21). change (first_dateO true 21) with 1%nat. change (level 17) with 21%nat. rewrite last21. pose proof q21_val as E. clear - E. lia.
 - exact P.
 - exact A.
 - exact B.
Qed.
