From L3 Require lin3e35_hcr lin3e35_kap lin3e38_lvl lin3e38_sz lin3e39_inst lin3e40_l3 lin3e40_w3 lin3e772_index lin3e774_residue lin3e9_inv.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv lin3e35_kap lin3e38_sz.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR lin3e9_unit.AP.
From L3 Require Import lin3e772_index lin3e35_hcr lin3e38_lvl lin3e774_residue lin3e40_w3 lin3e40_l3 lin3e39_inst.
Local Open Scope Z_scope.
Lemma second_digit k x :
 let P:=PL k 2 in let h:=(k+7)%nat in let M:=scale (S (S h)) in
 (3<=k)%nat -> x mod mZ h=c3h k ->
 exists d z,startT P x=d+z*M /\ marginSize P<d /\ d+marginSize P<M /\ marginSize P<scale h.
Proof.
 intros P h M K R.
 pose proof (land3_c3z k K) as W. rewrite (AP_R _ (regPL k 2 K)) in W.
 pose proof (P3_u k K) as U. pose proof (P3_ka k K) as Size.
 fold P in W,U,Size.
 pose proof (pow4_L P) as L. fold (scale (S P)) in L,W. rewrite scaleS in L,W.
 pose proof (Z.div_mod x (mZ h) ltac:(pose proof (mZ_pos h);lia)) as B.
 pose proof (Z.div_mod (c3z k) (mZ h) ltac:(pose proof (mZ_pos h);lia)) as C.
 rewrite R in B. change (c3z k=mZ h*(c3z k/mZ h)+c3h k) in C.
 destruct (scale_div (S (S h)) P ltac:(unfold h;lia)) as [v E]. fold M in E.
 assert (Em:M=4*mZ h) by (unfold M;rewrite scaleS;reflexivity).
 exists (5120*(5*Z.of_N (lK k)+2)+20),(8*v+c3z k/mZ h-x/mZ h).
 split.
 - unfold startT,chargeAt. rewrite Em in E |- *.
   replace ((8*v+c3z k/mZ h-x/mZ h)*(4*mZ h)) with
     (8*(v*(4*mZ h))+4*(mZ h*(c3z k/mZ h))-4*(mZ h*(x/mZ h))) by ring. lia.
 - pose proof (lK_Z k ltac:(lia)).
   assert (Mh:scale h=16384*4^Z.of_nat k) by (unfold h;rewrite scale_add,Z.mul_comm;reflexivity).
   unfold marginSize,M. rewrite !scaleS,Mh. lia.
Qed.
