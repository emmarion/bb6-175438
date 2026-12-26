From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e28_merge lin3e774_residue lin3e774_clock lin3e774_land lin3e38_lvl lin3e772_index lin3e9_inv lin3e774_third lin3e38_win lin3e38_k2 lin3e20_zone lin3e35_kap.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma first_digit k x :
 let P:=PL k 1 in let h:=(k+5)%nat in let M:=scale (S (S h)) in
 (3<=k)%nat -> x mod mZ h=c2K k ->
 exists d z,startT P x=d+z*M /\ marginSize P<d /\ d+marginSize P<M /\ marginSize P<scale h.
Proof.
 intros P h M K R.
 pose proof (P2_u k K) as U. pose proof (P2_ka k K) as Size. change (Pnx (PK k)) with P in U,Size.
 pose proof (c2z3 k K) as W.
 pose proof (Z.div_mod x (mZ h) ltac:(pose proof (mZ_pos h);lia)) as B.
 pose proof (Z.div_mod (c2z k) (mZ h) ltac:(pose proof (mZ_pos h);lia)) as C.
 rewrite R in B. change (c2z k=mZ h*(c2z k/mZ h)+c2K k) in C.
 destruct (scale_div (S (S h)) P ltac:(unfold h;lia)) as [v E]. fold M in E.
 assert (Em:M=4*mZ h) by (unfold M;rewrite scaleS;reflexivity).
 exists (-(12*Z.of_nat P+16+4*c2z k)),(8*v+c2z k/mZ h-x/mZ h).
 split.
 - unfold startT,chargeAt. rewrite Em in E |- *.
   replace ((8*v+c2z k/mZ h-x/mZ h)*(4*mZ h)) with
     (8*(v*(4*mZ h))+4*(mZ h*(c2z k/mZ h))-4*(mZ h*(x/mZ h))) by ring. lia.
 - assert (Mh:scale h=1024*4^Z.of_nat k) by (unfold h;rewrite scale_add,Z.mul_comm;reflexivity).
   assert (K3:64<=4^Z.of_nat k) by (change 64 with (4^3);apply Z.pow_le_mono_r;lia).
   unfold marginSize,M. rewrite !scaleS,Mh. lia.
Qed.
Theorem first_good k x :
 let P:=PL k 1 in let h:=(k+5)%nat in
 (3<=k)%nat -> x mod mZ h=c2K k -> middle P x -> good P h (startT P x).
Proof.
 intros P h K R [Lo Hi].
 pose proof (P2_ka k K) as J. change (Pnx (PK k)) with P in J.
 assert (Size:(3*h+4<=P)%nat) by (unfold h;lia).
 pose proof (first_digit k x K R) as E.
 assert (D:digits P h (startT P x)) by exact (conj Size E).
 assert (A:clock P (startT P x) 0 P (startT P x)) by (apply first_clock;unfold startT;lia).
 assert (X:0<=startT P x).
 { destruct (Z_le_gt_dec 0 (startT P x));[lia|].
   pose proof (far_enough _ _ _ _ _ _ D A ltac:(lia) ltac:(lia)).
   unfold startT,marginSize in *. lia. }
 split;[exact D|]. split;[exact X|].
 set (M:=scale (S (S h))). set (a:=chargeAt P (c2K k)).
 assert (W:mwin false P h h (Z.to_N (a mod M))=true) by exact (mwin2_K k K).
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
