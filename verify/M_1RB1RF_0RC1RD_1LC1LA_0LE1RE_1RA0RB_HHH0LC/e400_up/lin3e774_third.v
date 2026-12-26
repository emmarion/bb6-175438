From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e19_can.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e28_merge lin3e774_residue lin3e774_clock lin3e772_res lin3e774_ready lin3e774_land lin3e40_w4 lin3e38_lvl lin3e772_index lin3e9_inv.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma from_window P h A T :
 let M:=scale (S (S h)) in
 mwin false P h h (Z.to_N (A mod M))=true ->
 0<=T -> (exists z,T= -A+z*M) -> ready P h (Z.to_N T).
Proof.
 intros M W H [z E]. pose proof (scale_pos (S (S h))) as L. fold M in L.
 pose proof (proj2 (window_sign _ _ _ _ _ W)) as B. fold (scale (S (S h))) in B;fold M in B.
 pose proof (Z.mod_pos_bound A M L) as D.
 refine (first_ready P h _ _ _ _ W).
 - apply N2Z.inj_lt. rewrite Z2N.id,p4_NZ by lia. exact (proj2 D).
 - apply N2Z.inj. rewrite N2Z.inj_mod by (pose proof (p4_pos (S (S h)));lia).
   rewrite N2Z.inj_sub by (apply N2Z.inj_le;rewrite Z2N.id,p4_NZ by lia;fold (scale (S (S h)));fold M;lia).
   rewrite !p4_NZ,!Z2N.id by lia. fold (scale (S (S h)));fold M. rewrite E,Z.mod_add by lia.
   apply Z.mod_opp_l_nz;lia.
Qed.
Theorem third_good k x :
 let P:=PL k 3 in let h:=(k+9)%nat in
 (3<=k)%nat -> x mod mZ h=c4h k -> middle P x ->
 good P h (startT P x).
Proof.
 intros P h K R [Lo Hi].
 pose proof (P4_ka k K) as J. fold P in J.
 assert (Size:(3*h+4<=P)%nat) by (unfold h;lia).
 pose proof (third_digit k x K R) as E.
 assert (D:digits P h (startT P x)) by exact (conj Size E).
 assert (A:clock P (startT P x) 0 P (startT P x)) by (apply first_clock;unfold startT;lia).
 assert (X:0<=startT P x).
 { destruct (Z_le_gt_dec 0 (startT P x));[lia|].
   pose proof (far_enough _ _ _ _ _ _ D A ltac:(lia) ltac:(lia)).
   unfold startT,marginSize in *. lia. }
 split;[exact D|]. split;[exact X|].
 set (M:=scale (S (S h))). set (a:=chargeAt P (c4h k)).
 assert (W:mwin false P h h (Z.to_N (a mod M))=true) by exact (mwin4_K k K).
 destruct (scale_div (S (S h)) P ltac:(lia)) as [v V]. fold M in V.
 assert (F:startT P x= -a+(8*v-x/mZ h)*M).
 { pose proof (Z.div_mod x (mZ h) ltac:(pose proof (mZ_pos h);lia)) as U.
   rewrite R in U. unfold startT,a,chargeAt. rewrite V.
   assert (M4:M=4*mZ h) by (unfold M;rewrite scaleS;reflexivity).
   rewrite M4. nia. }
 split.
 - exact (from_window P h a _ W X (ex_intro _ _ F)).
 - apply (from_window P h a _ W);[pose proof (scale_pos (S (S P)));lia|].
   exists (8*v-x/mZ h+16*v). rewrite F,(scaleS (S P)),(scaleS P),V. fold M. ring.
Qed.
