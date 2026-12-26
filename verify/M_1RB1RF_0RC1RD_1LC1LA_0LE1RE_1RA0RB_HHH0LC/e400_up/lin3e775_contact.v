From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3r13_psi lin3e9_unit lin3e16_turn.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e774_residue lin3e35_hcr lin3e767_cross lin3e9_inv.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
From L3 Require Import lin3e35_kap lin3e38_sz lin3e772_index lin3e40_w4 lin3e38_lvl lin3e41_fin lin3e775_drop lin3e772_merge lin3e525_tick lin3e775_base lin3e775_seed.
Local Open Scope Z_scope.
Lemma low_contact k x a b :
 let P:=PL k 3 in let G:=(sixGap P-8)%N in
 (3<=k)%nat -> 352*scale P<15*chargeAt P x ->
 contactData P x G a b ->
 lowAim P a G=lowStart P x /\ label a b=KR P-3*x+6 /\
 (a<=LpN (S P))%N /\ (0<=lowStart P x -> (2<=a)%N).
Proof.
 intros P G K High C. pose proof (regPL k 3 K) as R. fold P in R.
 pose proof (index_from_contact (d4K k 0 0 0) x a b (lvg4_K k K) R C) as J.
 change (Z.of_N (bOf (S P) a)=KR P-4*x+4-Z.of_N 8) in J.
 destruct C as (Ha & Hg & B & U).
 pose proof (pow4_L P) as L. rewrite Nat2Z.inj_succ,Z.pow_succ_r in L by lia.
 pose proof (proj1 R) as Big. pose proof (LpN_lin P) as LB. unfold scale in High.
 split.
 - unfold lowAim,lowStart,scale,chargeAt. rewrite (low_correction P ltac:(lia)),(proj1 (proj2 R)).
   rewrite (KR_R _ R) in B. lia.
 - split;[unfold label;lia|]. split.
   + destruct (N.le_gt_cases a (LpN (S P)));[lia|].
     pose proof (proj2 (bank_comparison P a x 8 R Ha J) ltac:(lia)) as F.
     unfold edgeAt in F. lia.
   + intro Pos. unfold lowStart,scale,chargeAt in Pos.
     pose proof (bOf_psi _ _ Ha) as E. rewrite J in E.
     rewrite (psiO_R P R),uE_zero,(cQ_R P R),(KR_R P R) in E.
     unfold psi at 1 in E. lia.
Qed.
