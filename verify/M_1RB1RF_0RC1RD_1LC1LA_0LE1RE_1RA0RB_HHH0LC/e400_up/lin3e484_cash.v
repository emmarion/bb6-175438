From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e21_res lin3e35_kap lin3e36_res lin3b1_jump.
Import ListNotations.
From L3 Require Import lin3e35_hcr lin3e196_born lin3e213_train lin3e356_width lin3e205_arrival lin3e360_gap lin3e360_pair lin3e136_gap lin3e360_lower lin3e364_offset lin3e89_e83 lin3e89_arr lin3e484_width lin3e484_form lin3e364_cost lin3e89_dig lin3e83_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma old_offset ka i c :
 (3<=ka)%nat -> (S i<=i0K ka)%nat -> birth_cost (P0K ka) c ->
 offsetE ka i c=2-room_at ka i.
Proof.
 intros K J B. pose proof (offset_exact ka i c K J B) as O. cbv zeta in O.
 rewrite (signal ka i K),fourS in O.
 pose proof (PZ ka K). pose proof (lZ ka K).
 pose proof (p4_Lp (P0K ka-1)) as A. replace (S (P0K ka-1)) with (P0K ka) in A by lia.
 pose proof (p4_Lp (P0K ka)) as D. rewrite fourS in D.
 unfold room_at. rewrite LpN_eq. lia.
Qed.
Lemma old_bill ka i : (3<=ka)%nat -> (i<=i0K ka)%nat ->
 15*(arriveV ka i+p4 (S (baseE ka))+6*pZ ka+14)=fee15 ka i.
Proof.
 intros K J. pose proof (value_identity ka i) as V. cbv zeta in V.
 assert (F:fZ ka=16*p4 (P0K ka)).
 { rewrite fZ_pow by exact K. replace (P0K ka+2)%nat with (S (S (P0K ka))) by lia.
   rewrite <-p4_eq,!fourS. ring. }
 unfold fee15. rewrite F. rewrite (pre_value ka i K J) in V. fold (price_at ka i) in V.
 ring_simplify in V. ring_simplify. lia.
Qed.
Lemma old_backoff ka i : (3<=ka)%nat -> (i<=i0K ka)%nat ->
 15*(arriveV ka i+bk (baseE ka) 0-4)=fee15 ka i.
Proof.
 intros K J. rewrite <-(old_bill ka i K J). unfold bk.
 pose proof (offh3 (baseE ka) 0 ltac:(lia)) as A. cbn [Z.of_nat] in A.
 replace (baseE ka-1)%nat with (PK ka) by (unfold baseE,PK;lia).
 rewrite (proj2 (old_word (PK ka) ltac:(unfold PK;lia))), (kap_K ka K).
 unfold pZ. assert (showE:Z.of_nat (baseE ka)=2*Z.of_nat (P0K ka)+3) by (unfold baseE;lia).
 assert (R:Z.of_nat (PK ka)=2*Z.of_nat (P0K ka)+2) by (unfold PK;lia). lia.
Qed.
Theorem sent_identity ka i c :
 (3<=ka)%nat -> (S i<=i0K ka)%nat -> birth_cost (P0K ka) c ->
 15*sentE ka i c=sArr45 ka i+nArr15 ka i+90.
Proof.
 intros K J B.
 destruct (all_indices ka i K) as (A & N & _).
 pose proof (old_bill ka i K ltac:(lia)) as V.
 pose proof (gk_GK ka K i 1) as M. cbn [gk] in M. rewrite Nat.add_1_r in M.
 apply (f_equal Z.of_N) in M. rewrite N2Z.inj_add,N2Z.inj_mul in M.
 change (Z.of_N 16) with 16 in M.
 assert (F: fZ ka=4*(3*Z.of_N (LpN (P0K ka))+1)).
 { unfold fZ,wZ. rewrite <-(WWZ ka K),pow4_L. reflexivity. }
 unfold sentE,pair_width. rewrite (old_offset ka i c K J B),Nat2Z.inj_add,
   (generated_width ka i K ltac:(lia)),(generated_width ka (S i) K J).
 unfold room_at,eXK,dE,pK,dZK in *.
 assert (R:Z.of_nat (baseE ka)=2*pZ ka+3) by (unfold baseE,pZ;lia). unfold pZ in *. lia.
Qed.
