From L3 Require lin3e28_crit.
From Coq Require Import Arith List Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e15_cross lin3e35_mwin lin3e503_base lin3e503_back.
Import ListNotations.
From L3 Require Import lin3e22_climb lin3e509_shift lin3e28_merge lin3e510_bottom.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma extra_ok x h t :
 NF t -> more (okGS nil) (okGS t) -> okS t=okGS t ->
 Tv (lowW x h)=x -> okW (lowW x h) ->
 okb (lowW (4^N.of_nat (length t)*x+Tv t) (h+length t))=true.
Proof.
 intros F M A V O. set (u:=lowW x h) in *.
 assert (G:NF u) by apply NF_lowW.
 assert (B:okW (u++t)).
 { apply (improve u nil t eq_refl A M G). rewrite app_nil_r. exact O. }
 replace (4^N.of_nat (length t)*x+Tv t) with (Tv (u++t))
   by (rewrite lin3s7_blk.Tv_app,V;reflexivity).
 replace (h+length t)%nat with (length (u++t)) by
   (rewrite length_app;unfold u;rewrite lowW_length;reflexivity).
 rewrite lowW_Tv by (apply NF_app;auto).
 destruct (ok_complete _ B) as (l & s & E). exact (okS_okb _ _ _ E).
Qed.
Lemma upper_shift x h : 4*x+4<4^N.of_nat h -> x mod 256=128 -> okW (lowW x h) ->
 okb (lowW (4*x+4) (S h))=true /\ okb (lowW (4*(4*x+4)) (h+1))=true.
Proof.
 intros B M O. pose proof (N.div_mod x 256 ltac:(lia)).
 assert (V:Tv (lowW x h)=x).
 { pose proof (Tv_lowW x h) as A.
   assert (Z:x mod 4=0) by (symmetry;apply (N.mod_unique _ _ (64*(x/256)+32));lia).
   rewrite Z,N.add_0_r,N.mod_small in A;[exact A|rewrite Nat2N.inj_succ,N.pow_succ_r';lia]. }
 split.
 - replace (S h) with (h+1)%nat by lia.
   exact (extra_ok x h [pC] ltac:(repeat constructor) ltac:(vm_compute;split;congruence) eq_refl V O).
 - pose proof (extra_ok x h [pC;pD] ltac:(repeat constructor) ltac:(vm_compute;split;congruence) eq_refl V O) as A.
   change (okb (lowW (16*x+16) (h+2))=true) in A.
   replace (4*(4*x+4)) with (16*x+16) by lia.
   destruct (ok_complete _ (retain_ok _ (h+2) (h+1) ltac:(lia) (okb_ok _ A))) as (l & s & E).
   exact (okS_okb _ _ _ E).
Qed.
Theorem merge_upper P k h x :
 (2<=k<=h)%nat -> (2*k+h+2<=P)%nat -> 4*N.of_nat (2*P+1)+7<=4^N.of_nat k ->
 4*x+4<4^N.of_nat h -> x mod 256=128 -> okW (lowW x h) ->
 mwin false P k h (4^N.of_nat (S (S h))-(4*x+4))=true.
Proof.
 intros K D L B R O. destruct (upper_shift x h B R O) as [G H].
 assert (F:4^N.of_nat k<=4^N.of_nat h) by (apply N.pow_le_mono_r;lia).
 set (M:=4^N.of_nat (S (S h))).
 assert (E:M=4*4^N.of_nat (S h)) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 assert (W:4^N.of_nat (S h)=4*4^N.of_nat h) by (rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 set (v:=4*x+4) in *. assert (A:0<v) by (unfold v;lia).
 assert (Z:(M-v) mod 4=0).
 { replace (M-v) with ((4^N.of_nat (S h)-x-1)*4) by (unfold v in *;lia).
   apply N.Div0.mod_mul. }
 unfold mwin. cbv zeta. fold M.
 replace ((M-(M-v)) mod M) with v by (replace (M-(M-v)) with v by lia;symmetry;apply N.mod_small;lia).
 unfold lin3e28_crit.crB4. rewrite G,H,Z,N.div_small by lia.
 pose proof (Tv_lowW v (S h)) as U. fold M in U. rewrite (N.mod_small v M) in U by lia.
 rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le,!negb_true_iff,!N.eqb_neq. fold M.
 repeat split;try reflexivity;lia.
Qed.
