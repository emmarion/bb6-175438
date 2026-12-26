From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3e35_kap lin3e36_res lin3e196_entry lin3e196_balance lin3e17_any lin3b1_jump lin3e35_cst lin3e82_word lin3e107_cfold lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e196_short lin3e107_cons lin3e190_merge lin3c3_marker lin3e197_turn lin3e93_sweep lin3d0_closure lin3e197_span lin3e204_marker lin3e204_body lin3e38_lvk.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma budget ka i X n h :
 3<=ka -> S i<=i0K ka ->
 stopped (PbK ka) (atV ka i) (atB ka i) X n h ->
 (Z.of_nat n<=10*p4 (S (P0K ka)))%Z.
Proof.
 intros A B (_ & _ & _ & _ & H & _).
 unfold atB,full in H. rewrite (cl_P KE [] (fresh ka (S i))) in H by (discriminate || reflexivity).
 destruct (fresh_E ka (S i) A B) as [L E].
 pose proof (Ew_ub (fresh ka (S i))) as Q. rewrite L,E,<-p4_eq in Q.
 pose proof (lin3e35_cst.cellsW_le (fresh ka (S i))) as D. rewrite L in D,H.
 pose proof (gap_range ka i A B). pose proof (token_bound ka (S i) A B).
 pose proof (PZ ka A). pose proof (lZ ka A).
 pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as T. rewrite <-p4_eq in T.
 unfold PbK in *. rewrite base_scale in Q. cbn [hc kT tlen length tc] in H. lia.
Qed.
Lemma normal_bill W x U n k G :
 3<=x ->
 (forall l y r,
  resume l (lin3k_phi.stk (1::dg U)) (3+n) x y r -[tm]->*
  cfgK KE [0] W l (3*k+(3+n)) ([S0]^^(N.to_nat G) *> mk6 *> postY y r)) ->
 3*k+(3+n)+cl KE [0] W + N.to_nat G <= n + 9*length U + x + 20.
Proof.
 intros X R.
 assert (T:forall l r,
   cfgR l (3+n) (enc (2::dg U)) (([S0]^^(x-2) ++ mk6 ++ [S0]^^1 ++ mk6) *> r) -[tm]->*
   cfgR l (3*k+(3+n)) (regP [0] W) ((tc tE ++ [S0]^^(N.to_nat G) ++ mk6 ++ [S0]^^1 ++ mk6) *> r)).
 { intros l r. specialize (R l 3 r). rewrite body,post_split in R by lia.
   rewrite !Str_app_assoc. exact R. }
 apply conserve_R in T. rewrite !length_app,!len_p1 in T.
 change (2::dg U) with ([2]++dg U) in T.
 rewrite enc_app,rl_app,rl_dg in T.
 change (rl (lin3k_phi.enc [2])) with 5 in T.
 pose proof (lin3e35_cst.cellsW_le U).
 change (cl KE [0] W) with (rl (regP [0] W)+length (tc tE)). change Sym with sym in *. lia.
Qed.
