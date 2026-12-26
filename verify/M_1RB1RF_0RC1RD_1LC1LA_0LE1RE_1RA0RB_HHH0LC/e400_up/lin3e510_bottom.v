From Coq Require Import Arith List Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_inv lin3e15_cross lin3e35_mwin lin3e503_base lin3e503_back.
Import ListNotations.
From L3 Require Import lin3e19_head lin3e22_climb lin3e28_cert lin3e509_shift.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma improve u v w :
 okS v=okGS v -> okS w=okGS w ->
 more (okGS v) (okGS w) -> NF u -> okW (u++v) -> okW (u++w).
Proof.
 intros V W D F. replace u with (lowW (Tv u) (length u)) at 1 2 by (apply lowW_Tv;exact F).
 apply extend_ok;assumption.
Qed.
Lemma end_c v b : lastb b (v++[lin3k_phi.pA])=0%nat.
Proof. revert b. induction v as [|x v IH];intro b;[reflexivity|apply IH]. Qed.
Lemma swapped y h c :
 (2<=h)%nat -> y mod 256=189 -> y<4^N.of_nat h ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 okW (lowW a h) -> a+c+7<=M ->
 w3B c (lowW (y-1) h)=true.
Proof.
 intros H R B M a O V.
 pose proof (N.div_mod y 256 ltac:(lia)) as D. rewrite R in D.
 assert (D4:(y-1) mod 4=0) by (symmetry;apply (N.mod_unique _ _ (64*(y/256)+47));lia).
 assert (D16:(y-1) mod 16=12) by (symmetry;apply (N.mod_unique _ _ (16*(y/256)+11));lia).
 destruct h as [|h];[lia|].
 assert (A:M=4*4^N.of_nat (S h)) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 change (lowW (y-1) (S h)) with (pairOf (((y-1)/4^N.of_nat (S h)) mod 4)::lowW (y-1) h).
 rewrite N.div_small by lia. change (pairOf (0 mod 4)) with pD.
 set (v:=lowW (y-1) h).
 assert (L:length v=h) by apply lowW_length.
 assert (F:NF v) by apply NF_lowW.
 assert (T:Tv v=y-1).
 { pose proof (Tv_lowW (y-1) h) as E. rewrite D4,N.add_0_r,N.mod_small in E by lia. exact E. }
 assert (C:lastb 1 v=0%nat).
 { unfold v. replace h with (h-1+1)%nat at 1 by lia. rewrite lowW_app,(lowW_mod (y-1) 1).
   change (4^N.of_nat 2) with 16. rewrite D16. change (lowW 12 1) with [lin3k_phi.pA]. apply end_c. }
 pose proof (Tv_rp v 1%nat F ltac:(lia)) as U.
 rewrite L,T,rpf_split,C in U.
 change (Tv (rpu 1 v++[pC])+2*(y-1)+4=4*4^N.of_nat (S h)) in U.
 set (u:=rpu 1 v) in *.
 assert (J:length u=h) by (unfold u;rewrite rpu_length;exact L).
 assert (G:NF u) by apply NF_rpu.
 assert (X:a=Tv (u++[pC])) by (unfold a;lia).
 rewrite X in O,V. replace (S h) with (length (u++[pC])) in O by (rewrite length_app,J;cbn;lia).
 rewrite lowW_Tv in O by (apply NF_app;split;[exact G|repeat constructor]).
 pose proof (improve u [pC] [pDp] eq_refl eq_refl ltac:(vm_compute;split;congruence) G O) as W.
 destruct (ok_complete _ W) as (l & s & E).
 change (okb (u++[pDp]) && (Tv (u++[pDp])+c+7<=?4^N.of_nat (S (length (u++[pDp]))))=true)%bool.
 rewrite (okS_okb _ _ _ E). cbn [andb]. apply N.leb_le.
 rewrite length_app,J. cbn [length]. rewrite Nat.add_1_r. fold M.
 rewrite Tv_app in V |- *. cbn [Tv length tdg] in V |- *. lia.
Qed.
