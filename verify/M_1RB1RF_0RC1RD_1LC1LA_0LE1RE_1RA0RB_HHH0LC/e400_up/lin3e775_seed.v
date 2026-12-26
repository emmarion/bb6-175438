From L3 Require lin3e28_merge lin3e38_lvl lin3e40_w4 lin3e772_index lin3e774_clock lin3e774_land lin3e774_residue lin3e774_third lin3e9_inv.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e28_merge lin3e774_residue lin3e774_clock lin3e774_land lin3e9_inv.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR.
From L3 Require Import lin3e772_index lin3e774_third lin3e40_w4 lin3e38_lvl.
Local Open Scope Z_scope.
Definition lowStart P x := 24*scale P-chargeAt P x.
Theorem seed_shift k x b :
 let P:=PL k 3 in let h:=(k+9)%nat in let T:=b*scale P-chargeAt P x in
 (3<=k)%nat -> x mod mZ h=c4h k ->
 digits P h T /\ (0<=T -> good P h T).
Proof.
 intros P h T K R.
 pose proof (P4_ka k K) as J. fold P in J.
 assert (Size:(3*h+4<=P)%nat) by (unfold h;lia).
 set (M:=scale (S (S h))). set (a:=chargeAt P (c4h k)).
 destruct (scale_div (S (S h)) P ltac:(lia)) as [v V]. fold M in V.
 assert (D:digits P h T).
 { destruct (third_digit k x K R) as (d & z & E & L & U & H). fold P h M in E,L,U,H.
   split;[assumption|]. exists d,(z+(b-8)*v). split;[|exact (conj L (conj U H))].
   unfold T. unfold startT in E. rewrite V in E |- *. nia. }
 split;[exact D|]. intro X. split;[exact D|]. split;[exact X|].
 assert (W:mwin false P h h (Z.to_N (a mod M))=true) by exact (mwin4_K k K).
 assert (F:T= -a+(b*v-x/mZ h)*M).
 { pose proof (Z.div_mod x (mZ h) ltac:(pose proof (mZ_pos h);lia)) as U.
   rewrite R in U. unfold T,a,chargeAt. rewrite V.
   assert (M4:M=4*mZ h) by (unfold M;rewrite scaleS;reflexivity).
   rewrite M4. nia. }
 split.
 - exact (from_window P h a _ W X (ex_intro _ _ F)).
 - apply (from_window P h a _ W);[pose proof (scale_pos (S (S P)));lia|].
   exists (b*v-x/mZ h+16*v). rewrite F,(scaleS (S P)),(scaleS P),V. fold M. ring.
Qed.
