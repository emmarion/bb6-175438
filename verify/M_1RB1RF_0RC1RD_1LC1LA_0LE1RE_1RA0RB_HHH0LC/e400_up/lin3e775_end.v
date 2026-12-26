From BusyCoq Require BB62 Helper TM.
From L3 Require lin3b1_jump lin3d28_dd lin3e15_psi lin3e17_ddj lin3e17_word lin3e22_aend lin3e22_climb lin3k_phi lin3r_rules lin3s7_blk lin3t_round.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3d28_dd lin3s7_blk lin3e15_psi lin3e17_word lin3e17_ddj lin3e22_climb lin3e22_aend.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR.
Local Open Scope Z_scope.
Lemma variable_end p h hb u0 (n1:nat) g l rr L :
 (2<=h)%nat -> (4*N.of_nat (2*p+1)+7<=4^N.of_nat h)%N -> NF u0 ->
 length ((u0++repCA (h-1))++[pB;pDp;pB])=L -> (L<=2*p+1)%nat ->
 (62<=N.of_nat n1)%N -> (4100<=g)%N ->
 let u:=u0++repCA (h-1) in
 NF u /\ (length u+3=L)%nat /\ okG (wEof hb u) /\
 cfgR l n1 (reg hb (u++[pB;pDp;pB])) (tc t1 *> [S0]^^2 *> Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+
 cfgR l (N.to_nat (N.of_nat n1+9)) (enc (fst (phiFN (FE (L+3) tE) (idx (wEof hb u)))))
       (tc tE *> [S0]^^(N.to_nat (g-4)) *> rr).
Proof.
 intros H S0 N0 Len Cap Big G u.
 assert (Lu:(length u+3=L)%nat) by (unfold u;rewrite length_app in Len;cbn [length] in Len;lia).
 assert (Hu:NF u) by (apply NF_app;split;[exact N0|apply NF_repCA]).
 assert (E:okG (wEof hb u)).
 { unfold u. replace (h-1)%nat with (S (h-2)) by lia. apply okG_wE;[exact N0|].
   unfold u in Lu. rewrite length_app,repCA_length in Lu.
   pose proof (LpN_ge (2*(h-2)+6)).
   pose proof (p4_le h (2*(h-2)+6)%nat ltac:(lia)). lia. }
 split;[exact Hu|]. split;[exact Lu|]. split;[exact E|].
 pose proof (e17_ddj_iter hb u g l (N.of_nat n1) rr Hu E Big G) as Path.
 rewrite Nat2N.id in Path. replace (length u+6)%nat with (L+3)%nat in Path by lia. exact Path.
Qed.
