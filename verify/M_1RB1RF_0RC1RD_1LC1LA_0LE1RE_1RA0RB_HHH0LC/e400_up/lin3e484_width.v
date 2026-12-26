From L3 Require lin3r_count.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3e13_turn lin3e16_res lin3e21_res lin3e35_kap lin3e36_res lin3e78_old lin3e196_entry lin3e196_balance lin3b1_jump lin3e82_word.
Import ListNotations.
From L3 Require Import lin3e36_ar lin3e196_spill lin3e196_short lin3s7_blk lin3e356_width lin3e106_width lin3e364_width lin3e89_arr lin3e484_packet lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma signal ka i : (3<=ka)%nat ->
 strength ka i=2*Z.of_N (GK ka i)+6*pZ ka+14.
Proof.
 intro K. unfold strength. rewrite (o_sZ ka i K),(GKZ ka K).
 unfold Gz,pZ. pose proof (PZ ka K). ring_simplify. lia.
Qed.
Theorem generated_width ka i : (3<=ka)%nat -> (i<=i0K ka)%nat ->
 Z.of_nat (lsLen (packetK (lin3e78_old.chk ka i)))=Z.of_N (GK ka i)+7*pZ ka+21.
Proof.
 intros K J. pose proof (fresh_bounds ka i K J) as F.
 pose proof (signal ka i K) as A.
 set (y:=(Cn (P0K ka)-GK ka i)%N).
 assert (E:2*Z.of_N y+strength ka i+8=4*p4 (S (P0K ka))).
 { unfold y,strength. rewrite (o_YZ ka i K J),p4_eq,(WWZ ka K). ring. }
 assert (L:Z.of_N y+6*Z.of_nat (P0K ka)+10<=2*p4 (S (P0K ka)))
  by (unfold PbK in F;lia).
 pose proof (count_packet (P0K ka) y (divisible ka i K J) (o_lt ka i K J) L) as C.
 unfold lin3e78_old.chk,nk,Wk,wk,hk,Yk. rewrite (gk_GK ka K 0 i).
 replace (0+i)%nat with i by reflexivity. fold y. rewrite C. unfold pZ in *. lia.
Qed.
Lemma packet_round W B : rnd W=(B,false,true) ->
 (lsLen (chK W)+2=6*length B+N.to_nat (cellsW B)+8)%nat.
Proof.
 intro R. pose proof (lin3k_phi.bridge [] W tE (Forall_nil _) (or_introl eq_refl)) as T.
 rewrite R in T. cbn [app addLast] in T. apply roundT_cells in T.
 change (rl (chX W)+tlen tE+4=rl (regP [] B)+tlen tE+3)%nat in T.
 rewrite chX_dec,rl_regP in T by reflexivity.
 change (S (rl (lin3r_count.dec (chK W)))+tlen tE+4=
 6*length B+N.to_nat (cellsW B)+8+hc []+tlen tE+3)%nat in T.
 rewrite (stack_length _ (chK_ge2 W)) in T.
 change (kc (chK W)) with (lsLen (chK W)) in T. cbn [hc rl rtl] in T. lia.
Qed.
Lemma bridge_size ka i : (3<=ka)%nat -> (i<=i0K ka)%nat ->
 bridgeGap ka i=strength ka i+Z.of_N (GK ka i)+3*pZ ka+11.
Proof.
 intros K J. pose proof (packet_round _ _ (birth ka i)) as A.
 pose proof (generated_width ka i K J) as W. unfold packetK in W.
 rewrite lsLen_app in W. cbn [lsLen] in W.
 rewrite (proj1 (fresh_E ka i K J)) in A.
 unfold bridgeGap,sent,token,PbK,pZ in *. lia.
Qed.
Lemma pre_value ka i : (3<=ka)%nat -> (i<=i0K ka)%nat ->
 atV ka i=29*Z.of_N (GK ka i)+2*dZK ka-3*pZ ka-11.
Proof.
 intros K J. unfold atV. rewrite (bridge_size ka i K J), (signal ka i K),(signal ka (S i) K).
 pose proof (gk_GK ka K i 1) as A. cbn [gk] in A. rewrite Nat.add_1_r in A.
 apply (f_equal Z.of_N) in A. rewrite N2Z.inj_add,N2Z.inj_mul in A.
 change (Z.of_N 16) with 16 in A. unfold dZK. lia.
Qed.
