From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e28_merge lin3e774_residue lin3e774_clock lin3e774_land lin3e38_lvl lin3e772_index lin3e9_inv lin3e774_third lin3e40_w3 lin3e40_l3 lin3e786_digit.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem second_good k x :
 let P:=PL k 2 in let h:=(k+7)%nat in
 (3<=k)%nat -> x mod mZ h=c3h k -> middle P x ->
 good P h (startT P x).
Proof.
 intros P h K R [Lo Hi].
 pose proof (P3_ka k K) as J. fold P in J.
 assert (Size:(3*h+4<=P)%nat) by (unfold h;lia).
 pose proof (second_digit k x K R) as E.
 assert (D:digits P h (startT P x)) by exact (conj Size E).
 assert (A:clock P (startT P x) 0 P (startT P x)) by (apply first_clock;unfold startT;lia).
 assert (X:0<=startT P x).
 { destruct (Z_le_gt_dec 0 (startT P x));[lia|].
   pose proof (far_enough _ _ _ _ _ _ D A ltac:(lia) ltac:(lia)).
   unfold startT,marginSize in *. lia. }
 split;[exact D|]. split;[exact X|].
 set (M:=scale (S (S h))). set (a:=chargeAt P (c3h k)).
 assert (W:mwin false P h h (Z.to_N (a mod M))=true) by exact (mwin3_K k K).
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
