From L3 Require lin3e35_hcr lin3e38_lvl lin3e38_sz lin3e40_w4 lin3e772_index lin3e9_inv lin3k_phi lin3s7_blk.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3s7_blk lin3e9_inv lin3e38_sz.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR lin3e9_unit.AP.
From L3 Require Import lin3k_phi lin3e772_index lin3e35_hcr lin3e38_lvl lin3e40_w4.
Local Open Scope Z_scope.
Definition scale (p:nat) := 4^Z.of_nat p.
Lemma scaleS p : scale (S p)=4*scale p.
Proof. unfold scale. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.
Lemma scale_add p n : scale (p+n)=scale p*scale n.
Proof. unfold scale. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. reflexivity. Qed.
Lemma scale_pos p : 0<scale p.
Proof. unfold scale. apply Z.pow_pos_nonneg;lia. Qed.
Lemma scale_div n p : (n<=p)%nat -> exists z,scale p=z*scale n.
Proof. intro H. exists (scale (p-n)). rewrite <-scale_add. f_equal. lia. Qed.
Definition middle P x :=
 112*scale P<15*chargeAt P x /\ chargeAt P x<8*scale P+3*Z.of_nat P+12.
Definition startT P x := 8*scale P-chargeAt P x.
Definition marginSize P := 5*Z.of_nat (2*P+1)+16.
Theorem third_digit k x :
 let P:=PL k 3 in let h:=(k+9)%nat in let M:=scale (S (S h)) in
 (3<=k)%nat -> x mod mZ h=c4h k ->
 exists d z, startT P x=d+z*M /\ marginSize P<d /\ d+marginSize P<M /\
 marginSize P<scale h.
Proof.
 intros P h M K R.
 destruct (land4 k K) as [w W]. rewrite (AP_R _ (regPL k 3 K)) in W.
 pose proof (P4_u k K) as U. pose proof (P4_ka k K) as Size.
 fold P h in W,U,Size.
 set (V:=Z.of_N (Tv (uL4 (k-3)++[pB]))).
 destruct (scale_div (S h) P ltac:(unfold h;lia)) as [v E].
 change (scale P=v*mZ h) in E.
 pose proof (pow4_L P) as L. fold (scale (S P)) in L. rewrite scaleS in L.
 pose proof (Z.div_mod x (mZ h) ltac:(pose proof (mZ_pos h);lia)) as B.
 rewrite R in B.
 assert (Em:M=4*mZ h) by (unfold M;rewrite scaleS;reflexivity).
 exists (4*V+20),(-6*v+w-x/mZ h).
 split.
 - unfold startT,chargeAt. rewrite Em.
   replace ((-6*v+w-x/mZ h)*(4*mZ h)) with
    (-24*(v*mZ h)+4*(w*mZ h)-4*(mZ h*(x/mZ h))) by ring.
   unfold V. lia.
 - pose proof (uvi4_Tv (k-3)) as F.
   apply (f_equal Z.of_N) in F. rewrite !N2Z.inj_add,!N2Z.inj_mul in F.
   fold V in F. change (Z.of_N 4096000) with 4096000 in F. change (Z.of_N 12920) with 12920 in F.
   assert (Ev:4^Z.of_nat k=64*Z.of_N (4^N.of_nat (k-3))%N).
   { rewrite N2Z.inj_pow,nat_N_Z. change (Z.of_N 4) with 4.
     replace (Z.of_nat k) with (3+Z.of_nat (k-3)) at 1 by lia. rewrite Z.pow_add_r by lia. reflexivity. }
   assert (Mh:scale h=262144*4^Z.of_nat k).
   { unfold h. rewrite scale_add,Z.mul_comm. reflexivity. }
   unfold marginSize,M. rewrite !scaleS.
   pose proof (scale_pos k). unfold scale in H. repeat split;lia.
Qed.
