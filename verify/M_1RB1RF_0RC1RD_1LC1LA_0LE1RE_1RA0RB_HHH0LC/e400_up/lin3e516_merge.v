From L3 Require lin3e28_crit.
From Coq Require Import Arith List Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e35_mwin lin3e503_back lin3e22_climb lin3e509_shift lin3e28_merge lin3e510_bottom lin3e511_test.
Import ListNotations.
From L3 Require Import lin3e516_unit.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma third_shift x h :
 (5<=h)%nat -> 4*x+20<4^N.of_nat h -> x mod 1024=768 -> okW (lowW x h) ->
 okb (lowW (4*x+20) (S h))=true /\ okb (lowW (4*(4*x+20)) (h+1))=true.
Proof.
 intros H B M O.
 destruct (split_unit x h H ltac:(lia) M O) as (u & E & F & _ & T).
 set (t:=[lin3k_phi.pA;pD;pD;pC;pC]).
 assert (NF0:NF (pD::u)) by (constructor;[reflexivity|exact F]).
 assert (NF1:NF ((pD::u)++t)) by (apply NF_app;split;[exact NF0|repeat constructor]).
 assert (V:okW ((pD::u)++t)).
 { rewrite E in O. apply (improve _ base3 t eq_refl eq_refl ltac:(vm_compute;split;congruence) NF0 O). }
 assert (J:length ((pD::u)++t)=S h).
 { pose proof (lowW_length x h) as A. rewrite E in A.
   rewrite length_app in A |- *. unfold base3,t in *. cbn [length] in A |- *. lia. }
 assert (I:Tv ((pD::u)++t)=4*x+20).
 { rewrite lin3s7_blk.Tv_app in T |- *.
   change (256*Tv (pD::u)+768=x) in T.
   change (1024*Tv (pD::u)+3092=4*x+20). lia. }
 assert (Q:lowW (4*x+20) (S h)=(pD::u)++t).
 { rewrite <-I,<-J. apply lowW_Tv. exact NF1. }
 rewrite <-Q in V,I. split.
 - destruct (ok_complete _ V) as (l & s & A). exact (okS_okb _ _ _ A).
 - pose proof (extra_ok _ _ [pD] ltac:(repeat constructor) ltac:(vm_compute;split;congruence) eq_refl I V) as A.
   change (okb (lowW (4*(4*x+20)+0) (S h+1))=true) in A.
   rewrite N.add_0_r in A.
   destruct (ok_complete _ (retain_ok _ (S h+1) (h+1) ltac:(lia) (okb_ok _ A))) as (l & s & D).
   exact (okS_okb _ _ _ D).
Qed.
Theorem third_merge P k h x :
 (5<=k<=h)%nat -> (2*k+h+2<=P)%nat -> 4*N.of_nat (2*P+1)+7<=4^N.of_nat k ->
 4*x+20<4^N.of_nat h -> x mod 1024=768 -> okW (lowW x h) ->
 mwin false P k h (4^N.of_nat (S (S h))-(4*x+20))=true.
Proof.
 intros K D L B R O. destruct (third_shift x h ltac:(lia) B R O) as [G H].
 assert (F:4^N.of_nat k<=4^N.of_nat h) by (apply N.pow_le_mono_r;lia).
 set (M:=4^N.of_nat (S (S h))).
 assert (E:M=4*4^N.of_nat (S h)) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 assert (W:4^N.of_nat (S h)=4*4^N.of_nat h) by (rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 set (v:=4*x+20) in *. assert (A:0<v) by (unfold v;lia).
 assert (Z:(M-v) mod 4=0).
 { replace (M-v) with ((4^N.of_nat (S h)-x-5)*4) by (unfold v in *;lia).
   apply N.Div0.mod_mul. }
 unfold mwin. cbv zeta. fold M.
 replace ((M-(M-v)) mod M) with v by (replace (M-(M-v)) with v by lia;symmetry;apply N.mod_small;lia).
 unfold lin3e28_crit.crB4. rewrite G,H,Z,N.div_small by lia.
 pose proof (Tv_lowW v (S h)) as U. fold M in U. rewrite (N.mod_small v M) in U by lia.
 rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le,!negb_true_iff,!N.eqb_neq. fold M.
 repeat split;try reflexivity;lia.
Qed.
