From Coq Require Import Arith List Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e35_mwin lin3e503_back.
Import ListNotations.
From L3 Require Import lin3e19_head lin3e22_climb lin3e28_cert lin3e28_head.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fresh_head y h c :
 (4<=h)%nat -> (y+1) mod 4=0 -> y+1<4^N.of_nat h ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 a mod 4=0 -> okW (lowW (a-4) h) -> a+c+7<=M -> 8<=c ->
 head1B 0 (lowW (y+1) h) c=true.
Proof.
 intros H R B M a A O V J. destruct h as [|h];[lia|].
 assert (E:M=4*4^N.of_nat (S h)) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 change (lowW (y+1) (S h)) with (pairOf (((y+1)/4^N.of_nat (S h)) mod 4)::lowW (y+1) h).
 rewrite N.div_small by lia. change (pairOf (0 mod 4)) with pD.
 set (v:=lowW (y+1) h). assert (L:length v=h) by apply lowW_length.
 assert (F:NF v) by apply NF_lowW.
 assert (T:Tv v=y+1).
 { pose proof (Tv_lowW (y+1) h) as D. rewrite R,N.add_0_r,N.mod_small in D by lia. exact D. }
 set (w:=rpf f0 1 v).
 assert (G:NF w).
 { unfold w. rewrite rpf_split. apply NF_app. split;[apply NF_rpu|].
   constructor;[destruct (lastb 1 v);reflexivity|constructor]. }
 pose proof (Tv_rp v 1%nat F ltac:(lia)) as U. fold w in U. rewrite L,T in U.
 change (2*N.of_nat 1+2) with 4 in U.
 assert (W:Tv w=a-4) by (unfold a;lia).
 assert (I:lowW (a-4) (S h)=w).
 { pose proof (lowW_Tv w G) as P. unfold w at 2 in P. rewrite rpf_length,L,W in P. exact P. }
 assert (Q:rndK 0 w=Some (lowW (a-4) (S h),0%nat)) by (rewrite I;reflexivity).
 set (b:=lowW (a-4) (S h)) in *.
 assert (Z:length b=S h) by apply lowW_length.
 assert (Y:forallb nfz b=true).
 { apply forallb_forall. pose proof (NF_lowW (a-4) (S h)) as N. unfold NF in N. rewrite Forall_forall in N. exact N. }
 assert (P:Tv b=a-4) by (rewrite I;exact W).
 destruct (ok_complete _ O) as (l & s & X).
 unfold head1B. change (plo pD) with 1%nat. fold w. rewrite Q.
 destruct b as [|b r];[discriminate|]. rewrite (okS_okb _ _ _ X),Y,P,W,L.
 cbn [length] in Z. replace (length r) with h by lia. fold M.
 rewrite !andb_true_iff,!N.leb_le,N.eqb_eq. change (N.of_nat 0) with 0. repeat split;try apply Nat.eqb_refl;lia.
Qed.
