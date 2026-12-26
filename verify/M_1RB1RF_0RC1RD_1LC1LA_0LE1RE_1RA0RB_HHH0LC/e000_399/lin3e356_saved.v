From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3e82_word lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e196_short lin3e190_merge lin3c3_marker lin3s7_blk lin3d0_closure lin3e197_span lin3e204_marker lin3e204_body lin3e136_gap lin3e107_cons lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma normal_sum W x U n k G :
 3<=x ->
 (forall l y r,
  resume l (lin3k_phi.stk (1::dg U)) (3+n) x y r -[tm]->*
  cfgK KE [0] W l (3*k+(3+n)) ([S0]^^(N.to_nat G) *> mk6 *> postY y r)) ->
 3*k+(3+n)+cl KE [0] W + N.to_nat G = 3+n+rl (enc (2::dg U))+(x-2).
Proof.
 intros X R.
 assert (T:forall l r,
   cfgR l (3+n) (enc (2::dg U)) (([S0]^^(x-2) ++ mk6 ++ [S0]^^1 ++ mk6) *> r) -[tm]->*
   cfgR l (3*k+(3+n)) (regP [0] W) ((tc tE ++ [S0]^^(N.to_nat G) ++ mk6 ++ [S0]^^1 ++ mk6) *> r)).
 { intros l r. specialize (R l 3 r). rewrite body,post_split in R by lia.
   rewrite !Str_app_assoc. exact R. }
 apply conserve_R in T. rewrite !length_app,!len_p1 in T.
 change (cl KE [0] W) with (rl (regP [0] W)+length (tc tE)). change Sym with sym in *. lia.
Qed.
Lemma saved_width q V B X n h U :
 stopped q V B X n h -> length U=S q ->
 (cellsW U=cellsW X+N.of_nat h)%N ->
 3+n+rl (enc (2::dg U))=B+6.
Proof.
 intros (_ & LX & _ & _ & Full & _) L C.
 unfold full in Full. rewrite cl_P in Full by (discriminate || reflexivity).
 cbn [hc tlen kT tc length] in Full.
 change (3+n+(5+rl (enc (dg U)))=B+6). rewrite rl_dg,L. lia.
Qed.
