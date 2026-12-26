From BusyCoq Require BB62.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e15_cross lin3e40_w3 lin3e40_w4.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e269_low.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition safe (w:list ps) :=
 Tv w+4*N.of_nat (length w)+4<=4^N.of_nat (S (length w)).
Definition strong w s :=
 4^N.of_nat (S (length w)) <= 3*s+Tv w+4*N.of_nat (length w)+4.
Lemma safe_prepend x w s :
 nfz x=true -> safe (x::w) ->
 okGS w=Some (LpN (length w),s) -> strong w s ->
 exists t, okGS (x::w)=Some (LpN (length (x::w)),t) /\ strong (x::w) t.
Proof.
 unfold safe,strong. cbn [length Tv].
 rewrite (lin3s7_blk.pow4_S (S (length w))), LpN_S.
 intros F H E B. pose proof (pow4_Lp (length w)) as U.
 pose proof (LpN_pos (length w)) as L.
 destruct x;try discriminate F;cbn [tdg] in H |- *.
 all: first [pose proof (okGS_D _ _ _ E) as C; eexists;split;[exact C|lia]
            |pose proof (okGS_C _ _ _ E) as C; eexists;split;[exact C|lia]
            |pose proof (okGS_B _ _ _ E) as C; eexists;split;[exact C|lia]
            |pose proof (okGS_A _ _ _ E ltac:(lia)) as C; eexists;split;[exact C|lia]].
Qed.
Lemma clear_low X j :
 clearance (Z.of_N X) j -> safe (lowW X j).
Proof.
 intro C. unfold safe. rewrite lin3r20_jumpc.lowW_length.
 pose proof (Tv_lowW X j) as T.
 pose proof (mZ_pos j) as P.
 set (m:=mZ j) in *. set (x:=Z.of_N X) in *.
 pose proof (Z.div_mod x m ltac:(lia)) as D.
 pose proof (Z.mod_pos_bound x m P) as M.
 rewrite Z.mul_comm in D. specialize (C (x/m+1)%Z).
 fold m in C. rewrite Z.mul_add_distr_r in C. specialize (C ltac:(lia)).
 pose proof (f_equal Z.of_N T) as B.
 rewrite N2Z.inj_mod,N2Z.inj_pow,nat_N_Z in B.
 change (Z.of_N 4) with 4%Z in B.
 fold x in B. change (4^Z.of_nat (S j))%Z with m in B.
 assert (E:Z.of_N (4^N.of_nat (S j))=m).
 { rewrite N2Z.inj_pow,nat_N_Z. reflexivity. }
 lia.
Qed.
Lemma safe_word X h :
 (forall j, (1<=j<=h)%nat -> clearance (Z.of_N X) j) ->
 exists s, okGS (lowW X h)=Some (LpN h,s) /\ strong (lowW X h) s.
Proof.
 induction h as [|h IH];intro C.
 - exists 0. split;[reflexivity|apply N.le_refl].
 - destruct (IH ltac:(intros;apply C;lia)) as (s & E & B).
   pose proof (clear_low X (S h) (C (S h) ltac:(lia))) as H.
   pose proof (NF_lowW X (S h)) as F.
   replace (LpN h) with (LpN (length (lowW X h))) in E by (rewrite lin3r20_jumpc.lowW_length;reflexivity).
   replace (LpN (S h)) with (LpN (length (lowW X (S h)))) by (rewrite lin3r20_jumpc.lowW_length;reflexivity).
   cbn [lowW] in F,H |- *. inversion F;subst.
   eapply safe_prepend;[eassumption|exact H|exact E|exact B].
Qed.
Lemma ordinary_tests w : NF w -> okS w=okGS w.
Proof.
 induction w as [|x w IH];intro F;[reflexivity|].
 inversion F;subst. cbn [okS okGS]. rewrite IH by assumption.
 destruct (okGS w) as [[l s]|];destruct x;try reflexivity;discriminate.
Qed.
