From L3 Require lin3e308_factor lin3e92_crossz lin3v20_tail4 lin3w08_flag lin3w08_pow lin3w08_turn lin3w11_tests lin3x07_four.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e83_law lin3e227_relay lin3e308_gate lin3e308_test lin3e221_loop lin3e368_origin lin3e787_stop lin3h05_origin lin3h92_meter.
Local Open Scope Z_scope.
Theorem line_four_price n :
 let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (7<=k)%nat -> (first_dateO true k<=Q)%nat ->
 0<y -> 9*(266864896*y)<=2^pK k -> 2^pK k<=160*(266864896*y) -> lin3x07_four.fourPrice n.
Proof.
 intros k Q y K FD Y A B. unfold lin3x07_four.fourPrice. fold k. fold Q. change (1021^2*256) with 266864896 in *.
 pose proof (lin3v20_tail4.large_line true n Q FD) as Lg. fold k in Lg.
 set (i:=nextEight (indexO true Q+8)) in *. set (t:=twoExtra (S (S (countO true Q)))) in *.
 assert (Ei:i=(17+8*(Q+2))%nat) by (unfold i,nextEight,indexO;cbn [origin];clear;lia).
 assert (Et:t=(2+2*(Q+2))%nat) by (unfold t,twoExtra,countO;cbn [origin];clear;lia).
 pose proof (four_valid _ _ _ Lg) as Vd.
 destruct (lin3e308_factor.four_amounts k i t ltac:(clear - K;lia) Lg) as (B1 & C1 & D1 & _).
 assert (U:amount k i t=y) by (rewrite Ei,Et;exact (meter_formulaL k (Q+2))).
 split;[|split;[|split;[|split]]].
 - rewrite merge_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite U. clear - Y A. generalize dependent (2^pK k). intros. lia.
 - rewrite merge_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite B1,U. clear - Y A. generalize dependent (2^pK k). intros. lia.
 - rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite C1,U. clear - Y A. generalize dependent (2^pK k). intros. lia.
 - rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite D1,U. clear - Y A. generalize dependent (2^pK k). intros. lia.
 - assert (Yf:Yq k (i+6) (2+S (S t))=1021^2*2^8*(Yq k 17 4*lam2^Z.of_nat (Q+2))).
   { rewrite Ei,Et. apply lin3w08_flag.yq_line;clear;lia. }
   rewrite Yf. fold (measuredL k Q). fold y. change (1021^2*2^8) with 266864896. split;[exact A|exact B].
Qed.
Definition q25 : nat := Z.to_nat 239831378496475.
Lemma q25_val : Z.of_nat q25=239831378496475.
Proof. unfold q25. apply Z2Nat.id. discriminate. Qed.
Lemma scale25 : pK 25=8631899285793447.
Proof. rewrite lin3e92_crossz.pK_l. vm_compute. reflexivity. Qed.
Lemma y25_val : Yq 25 17 4=3664548691654454499265139251635051036672.
Proof. vm_compute. reflexivity. Qed.
Lemma y25_pos : 0<Yq 25 17 4.
Proof. vm_compute. reflexivity. Qed.
Lemma meas25 : measuredL 25 q25=lam2^239831378496477*3664548691654454499265139251635051036672.
Proof.
 unfold measuredL. rewrite y25_val.
 replace (Z.of_nat (q25+2)) with 239831378496477 by (rewrite Nat2Z.inj_add,q25_val;reflexivity). apply Z.mul_comm.
Qed.
Lemma band_up25 : lam2^239831378496477*(44*266864896*3664548691654454499265139251635051036672)<=2*2^8631899285793447.
Proof.
 apply (lin3w08_pow.le_bounds _ _ (lin3w08_pow.mulU (lin3w11_tests.zpU (lin3w11_tests.lxU 0) 239831378496477) (lin3w08_pow.upN (44*266864896*3664548691654454499265139251635051036672,0)))
   (lin3w08_pow.mulD (lin3w08_pow.dnN (2,0)) (1,8631899285793447))).
 - apply lin3w08_pow.mulU_ok;[apply Z.pow_nonneg;vm_compute;discriminate|vm_compute;discriminate| |apply lin3w08_pow.UB_const;vm_compute;discriminate].
   apply lin3w11_tests.zpU_ok;[vm_compute;discriminate|discriminate|exact (lin3w11_tests.lxU_ok 0)].
 - apply lin3w08_pow.mulD_ok;[apply lin3w08_pow.LB_const;vm_compute;discriminate|apply lin3w08_pow.LB_two;vm_compute;discriminate].
 - vm_compute. reflexivity.
Qed.
Lemma band_dn25 : 2*2^8631899285793447<=lam2^239831378496477*(48*266864896*3664548691654454499265139251635051036672).
Proof.
 apply (lin3w08_pow.le_bounds _ _ (lin3w08_pow.mulU (lin3w08_pow.upN (2,0)) (1,8631899285793447))
   (lin3w08_pow.mulD (lin3w08_pow.powD (lin3w08_pow.lamD 0) 239831378496477) (lin3w08_pow.dnN (48*266864896*3664548691654454499265139251635051036672,0)))).
 - apply lin3w08_pow.mulU_ok;[vm_compute;discriminate|apply Z.pow_nonneg;lia|apply lin3w08_pow.UB_const;vm_compute;discriminate|apply lin3w08_pow.UB_two;vm_compute;discriminate].
 - apply lin3w08_pow.mulD_ok;[apply lin3w08_pow.powD_ok;exact lin3w08_turn.lam2_dn|apply lin3w08_pow.LB_const;vm_compute;discriminate].
 - vm_compute. reflexivity.
Qed.
Lemma meter_alg w p c : 0<p -> w*(44*266864896*c)<=2*p -> 2*p<=w*(48*266864896*c) ->
 0<w*c /\ 44*(266864896*(w*c))<=2*p /\ 2*p<=48*(266864896*(w*c)).
Proof.
 intros P A B. replace (w*(44*266864896*c)) with (44*266864896*(w*c)) in A by ring. replace (w*(48*266864896*c)) with (48*266864896*(w*c)) in B by ring.
 revert A B. generalize (w*c). clear - P. intros. lia.
Qed.
Theorem meter25 : let y:=measuredL 25 q25 in 0<y /\ 44*(266864896*y)<=2*2^pK 25 /\ 2*2^pK 25<=48*(266864896*y).
Proof.
 cbv zeta. rewrite meas25,scale25. exact (meter_alg _ _ _ (Z.pow_pos_nonneg 2 8631899285793447 eq_refl ltac:(discriminate)) band_up25 band_dn25).
Qed.
Lemma range25 : 0<Z.of_nat q25<pK 25.
Proof. rewrite q25_val,scale25. split;reflexivity. Qed.
Theorem last25 : lastTurnL 25=q25.
Proof.
 destruct meter25 as (P & A & B).
 apply lin3w08_turn.line_band;[exact y25_pos|exact range25| |].
 - unfold chargeL. revert P B. generalize (measuredL 25 q25),(2^pK 25). clear. intros. lia.
 - unfold chargeL. rewrite lin3w08_turn.lam2_num. revert P A. generalize (measuredL 25 q25),(2^pK 25). clear. intros. lia.
Qed.
Lemma date_first25 : (first_dateO true (level 21)<=lastTurnL (level 21))%nat.
Proof.
 change (first_dateO true (level 21)) with (first_dateO true 25). change (first_dateO true 25) with 1%nat. change (level 21) with 25%nat. rewrite last25.
 pose proof q25_val as E. clear - E. lia.
Qed.
Theorem four_lift25 : lin3x07_four.fourLift 21.
Proof.
 destruct meter25 as (P & A & B). rewrite <-last25 in P,A,B.
 apply lin3x07_four.lift_of_price;[apply Nat.leb_le;reflexivity|exact date_first25|].
 apply (line_four_price 21).
 - apply Nat.leb_le. reflexivity.
 - exact date_first25.
 - exact P.
 - revert P A. change (level 21) with 25%nat. generalize (measuredL 25 (lastTurnL 25)),(2^pK 25). clear. intros. lia.
 - revert P B. change (level 21) with 25%nat. generalize (measuredL 25 (lastTurnL 25)),(2^pK 25). clear. intros. lia.
Qed.
