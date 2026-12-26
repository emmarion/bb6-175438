From L3 Require lin3e101_hand lin3e15_cross lin3e15_inst lin3e15_psi lin3e15_ucls lin3e28_merge lin3e28_step lin3e503_price lin3e516_unit lin3e9_inv lin3k_phi lin3r20_jumpc lin3s7_blk.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3s7_blk lin3e9_inv lin3e28_merge.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e15_ucls lin3e15_inst.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
From L3 Require Import lin3s7_blk lin3r20_jumpc lin3e15_psi lin3e15_cross lin3e15_ucls lin3e28_step lin3e28_merge lin3e101_hand lin3e503_price lin3e516_unit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Lemma base_price y k :
 okG (above_base y 4 k++base3) <-> solvent y 4 80 k.
Proof.
 pose proof (enough_iff y 4 80 k base3 eq_refl) as E.
 change (Z.of_N 80) with 80%Z in E. rewrite <-E.
 split.
 - intro H. destruct (lin3e28_merge.okGS_complete _ H) as (l & s & C). rewrite C. reflexivity.
 - destruct (okGS _) as [[l s]|] eqn:C;[intro;exact (proj1 (okGS_ok _ _ _ C))|discriminate].
Qed.
Lemma four_out u : NF u -> okG (u++base3) ->
 okG (u++uvo (ucz3 lin3k_phi.pA)).
Proof.
 intros F G. change (uvo _) with (base3++[pC]). rewrite app_assoc.
 assert (Nf:NF (u++base3)) by (apply NF_app;split;[exact F|repeat constructor]).
 apply okW_okG. apply okW_snocC;[exact Nf|exact (okG_NF_okW _ G Nf)|].
 intro E. apply app_eq_nil in E. destruct E as [_ E]. discriminate.
Qed.
Lemma four_value u : NF u -> Ev (u++base3)=Z.of_N (Tv (u++base3)).
Proof.
 intro F. rewrite Ev_app by exact F. rewrite lin3s7_blk.Tv_app,N2Z.inj_add,N2Z.inj_mul. reflexivity.
Qed.
Lemma four_split y P : (4<=P)%nat -> y mod 1024=768 ->
 lowW y P=above_base y 4 (P-4)++base3.
Proof.
 intros H R. replace P with (4+(P-4))%nat at 1 by lia.
 rewrite base_split,(lin3r20_jumpc.lowW_mod y 4).
 change (4^N.of_nat 5) with 1024. rewrite R. reflexivity.
Qed.
Lemma four_join y P u : (4<=P)%nat -> y mod 4=0 ->
 lowW y P=u++base3 -> y mod 1024=768 /\ u=above_base y 4 (P-4).
Proof.
 intros H M E.
 assert (R:y mod 1024=768).
 { pose proof (Tv_lowW y 4) as T.
   change (4^N.of_nat 5) with 1024 in T.
   replace P with (P-4+4)%nat in E by lia. rewrite lowW_app in E.
   assert (A:lowW y 4=base3).
   { pose proof (f_equal (@length ps) E) as L.
     rewrite !length_app,!lowW_length in L. change (length base3) with 4%nat in L.
     assert (D:length u=(P-4)%nat) by lia.
     apply (f_equal (skipn (P-4))) in E.
     rewrite !skipn_app,lowW_length,D,Nat.sub_diag,!skipn_all2 in E
       by (rewrite ?lowW_length;lia).
     rewrite (skipn_all2 (n:=(P-4)%nat) u ltac:(lia)) in E. exact E. }
   rewrite A,M in T. change (Tv base3) with 768 in T. lia. }
 split;[exact R|]. rewrite (four_split _ _ H R) in E. symmetry. exact (app_inv_tail _ _ _ E).
Qed.
