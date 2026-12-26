From L3 Require lin3ex7_c_ex1_branch lin3ex7_c_x52_kid lin3ex7_c_x54_level lin3ex7_c_x56_kid lin3ex7_c_x59_level lin3ex7_c_x61_kid lin3ex7_c_y03_kid lin3ex7_c_y03_level lin3ex7_exact lin3ex7_pow.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3y03_level lin3ex1_levels lin3ex7_levels.
Local Open Scope nat_scope.
Lemma top_ok : (1073741808<=?1073741808)%Z=true. Proof. reflexivity. Qed.
Definition levelX (k:nat) : Prop := exists t,tableW (wdt:=lin3ex7_exact.ex 1073741808 top_ok) k t=true.
Theorem levelX_enough k : levelX k -> levelOKw k.
Proof. intros (t & T). exists (lin3ex7_exact.ex 1073741808 top_ok). exists t. exact T. Qed.
Theorem levelX_finite k : levelX k -> exists t M,forall W,(M<=W)%Z -> tableW (wdt:=lin3ex7_exact.wd 1073741808 top_ok W) k t=true.
Proof. intros (t & T). exists t. exact (lin3ex7_exact.exact_enough _ top_ok k t T). Qed.
Theorem levelX_step k : levelX k -> stepAt k.
Proof. intro H. exact (tableW_step k (levelX_enough k H)). Qed.
Section Caps.
Context {wdt:lin3ex7_pow.Width}.
Lemma size_cap k z r : lin3ex7_c_y03_level.sizeT k z r=true -> (Z.of_nat z+16<=1073741808)%Z.
Proof.
 unfold lin3ex7_c_y03_level.sizeT. intro H. do 5 (apply both in H;destruct H as (H & _)). apply both in H. destruct H as (_ & H). apply Z.leb_le in H.
 pose proof lin3ex7_pow.wS_ok as B. apply Z.leb_le in B. clear - H B. lia.
Qed.
Lemma common_cap n0 z r : lin3ex7_c_y03_level.commonT n0 z r=true -> (Z.of_nat z+16<=1073741808)%Z.
Proof. unfold lin3ex7_c_y03_level.commonT. cbv zeta. intro H. do 3 (apply both in H;destruct H as (H & _)). exact (size_cap _ _ _ H). Qed.
Ltac parts := repeat match goal with X:(match _ with true => _ | false => false end)=true |- _ => apply both in X;destruct X end.
Lemma reg_cap n0 z r : regAnyW n0 z r=true -> (Z.of_nat z+16<=1073741808)%Z.
Proof.
 unfold regAnyW. intro H.
 destruct (lin3ex7_c_y03_level.regT n0 z r) eqn:E1; [|clear E1;destruct (foldThreeW n0 z r) eqn:E1;[|clear E1;destruct (lin3ex7_c_x54_level.regT1 n0 z r) eqn:E1;[|clear E1;destruct (lin3ex7_c_x59_level.regT2 n0 z r) eqn:E1;[|clear E1;rename H into E1]]]];
 unfold lin3ex7_c_y03_level.regT,foldThreeW,lin3ex7_c_x54_level.regT1,lin3ex7_c_x59_level.regT2,lin3ex7_c_ex1_branch.fullT in E1;cbv zeta in E1;parts;eapply common_cap;eassumption.
Qed.
Lemma kid_cap n0 z r : kidAnyW n0 z r=true -> (Z.of_nat z<=1000000)%Z.
Proof.
 unfold kidAnyW. intro H. apply Z.leb_le.
 destruct (lin3ex7_c_y03_kid.kidT n0 z (Z.to_nat (gC r mod 4)) r) eqn:E1;[|clear E1;destruct (lin3ex7_c_x52_kid.voidT n0 z r) eqn:E1;[|clear E1;destruct (lin3ex7_c_x56_kid.threeT n0 z r) eqn:E1;[|clear E1;destruct (lin3ex7_c_x61_kid.twoT n0 z r) eqn:E1;[|clear E1;rename H into E1]]]];
 unfold lin3ex7_c_y03_kid.kidT,lin3ex7_c_x52_kid.voidT,lin3ex7_c_x56_kid.threeT,lin3ex7_c_x61_kid.twoT,lin3ex7_c_ex1_branch.switchT in E1;apply both in E1;exact (proj1 E1).
Qed.
Lemma cap_table k t : tableW k t=true -> (k mod 4=0 -> (Z.of_nat k<=1000007)%Z) /\ (k mod 4<>1 -> (Z.of_nat k<=1073741799)%Z).
Proof.
 intro T. unfold tableW in T. destruct (k mod 4) as [|[|m]].
 - destruct t as [r|r|r|r];try discriminate T. apply both in T. destruct T as (_ & T). apply kid_cap in T. split;intros _;clear - T;lia.
 - split;intro N;[discriminate N|exfalso;exact (N eq_refl)].
 - split;intro N;[discriminate N|]. assert (C:exists r,regAnyW (k-5) (k-7) r=true).
   { destruct m as [|[|m]];destruct t as [r|r|r|r];try discriminate T;apply both in T;exists r;exact (proj2 T). }
   destruct C as (r & C). apply reg_cap in C. clear - C. lia.
Qed.
End Caps.
Theorem capW_kid k : k mod 4=0 -> levelOKw k -> (Z.of_nat k<=1000007)%Z.
Proof. intros M (w & t & T). exact (proj1 (cap_table (wdt:=w) k t T) M). Qed.
Theorem capW_reg k : k mod 4<>1 -> levelOKw k -> (Z.of_nat k<=1073741799)%Z.
Proof. intros M (w & t & T). exact (proj2 (cap_table (wdt:=w) k t T) M). Qed.
Theorem capW_line k : k mod 4=1 -> levelOKw k -> k<=166.
Proof. intros M (w & t & T). apply (cap_line k M). exists t. rewrite <-(line_same (wdt:=w) k t M). exact T. Qed.
Theorem capW_vacuous k0 : ~(forall k,k0<=k -> k mod 4<>1 -> levelOKw k).
Proof.
 intro H. set (n:=k0+Z.to_nat 1073741800). assert (M:(4*n) mod 4=0) by (rewrite Nat.mul_comm;apply Nat.Div0.mod_mul).
 assert (L:(Z.of_nat n>=1073741800)%Z) by (unfold n;rewrite Nat2Z.inj_add,Z2Nat.id by (clear;lia);clear;lia).
 assert (L0:k0<=4*n) by (unfold n;clear;lia).
 pose proof (capW_kid _ M (H _ L0 ltac:(rewrite M;discriminate))) as C. clearbody n. clear - C L. lia.
Qed.
