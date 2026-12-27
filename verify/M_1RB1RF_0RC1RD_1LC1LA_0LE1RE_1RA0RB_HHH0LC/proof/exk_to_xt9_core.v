(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper.
From L3 Require Import d0_to_e12_ret d28_to_d44_partial d31_to_e16_pi e17_to_f74_low e239_to_e506_start e26_to_e485_digits e27_to_xv8_fall
 e30_to_e40_chk e38_to_e772_index e39_to_w08_pow e732_to_v12_mid e774_to_e775_short e774_to_xu8_good e775_law_to_law e775_to_w45_switch
 e775_to_xu2_fall.
From L3 Require lin3e777_child.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3exk_contact.
(* the shorter child at the root's contact, for the whole band 352 X < 15 A <= 472 X (X = 4^P, A = 12P+16+4x; to leading order 88/15 < x/X <= 118/15). For any level k >= 3. *)
Import lin3d28_dd lin3s7_blk lin3e9_unit lin3e774_residue lin3e774_clock lin3e772_res lin3e774_tail lin3e767_cross lin3e9_inv lin3e35_kap
 lin3e772_index lin3e38_lvl lin3e38_win lin3e38_k2 lin3x05_good lin3e775_drop lin3e525_tick lin3e775_base lin3e775_seed lin3e775_clock lin3e775_law
 lin3e777_clock lin3e777_path lin3e777_bill lin3e777_child lin3e775_short lin3e775_fit lin3e775_finish lin3e775_walk lin3e38_sz lin3b1_jump
 lin3e20_zone lin3e35_hcr lin3e774_land lin3e774_third lin3r_rules lin3r13_psi.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque KR.
Lemma low_root P x a b e :
 let G:=(sixGap P-e)%N in RegSz P -> (e<=4096)%N -> 352*scale P<15*chargeAt P x ->
 contactData P x G a b ->
 lowAim P a G=lowStart P x /\ label a b=KR P-3*x+6 /\ (a<=LpN (S P))%N /\ (0<=lowStart P x -> (2<=a)%N).
Proof.
 intros G R E0 High C. destruct C as (Ha & Hg & B & U).
 pose proof (ample P R) as Am. pose proof (pow4_L P) as L. rewrite Nat2Z.inj_succ,Z.pow_succ_r in L by lia.
 pose proof (proj1 R) as Big. pose proof (LpN_lin P) as LB. unfold scale in High.
 assert (J:Z.of_N (bOf (S P) a)=KR P-4*x+4-Z.of_N e).
 { unfold G,sixGap in B. unfold sixGap in Am. rewrite lin3e0_fastphi.LpF_eq in B,Am. lia. }
 split.
 - unfold lowAim,lowStart,scale,chargeAt. rewrite (low_correction P ltac:(lia)),(proj1 (proj2 R)).
   rewrite (KR_R _ R) in B. lia.
 - split;[unfold label;lia|]. split.
   + destruct (N.le_gt_cases a (LpN (S P)));[lia|].
     pose proof (proj2 (bank_comparison P a x e R Ha J) ltac:(lia)) as F.
     unfold edgeAt in F. pose proof (N2Z.is_nonneg e). lia.
   + intro Pos. unfold lowStart,scale,chargeAt in Pos.
     pose proof (lin3e16_turn.bOf_psi _ _ Ha) as E. rewrite J in E.
     rewrite (psiO_R P R),uE_zero,(cQ_R P R),(KR_R P R) in E.
     unfold psi at 1 in E. lia.
Qed.
Theorem root_shift k x b : let P:=PL k 1 in let h:=(k+5)%nat in let T:=b*scale P-chargeAt P x in
 (3<=k)%nat -> x mod mZ h=c2K k -> digits P h T /\ (0<=T -> good P h T).
Proof. exact (lin3xd0_contact.root_seed k x b). Qed.
End lin3exk_contact.

Module lin3xt9_core.
(* What the visit that ends in a shorter child needs. A climber of size P with price x meets the slot of a row whose six-gap is short by e, with 352 X <
   15 A <= 472 X (X = 4^P, A = chargeAt P x = 12P+16+4x; to leading order 88/15 < x/X <= 118/15). The register size P, the digit count h and the price x
   are variables; no route, level or residue enters. *)
(* The slot met at price x: the six-gap is short by e <= 4096, the climber (a, b) is that of lin3e767_cross.contactData. *)
Import lin3d28_dd lin3s7_blk lin3e9_unit lin3e774_residue lin3e774_clock lin3e772_res lin3e774_tail lin3e767_cross lin3e9_inv lin3e35_kap
 lin3e772_index lin3e38_lvl lin3e38_win lin3e38_k2 lin3x05_good lin3e775_drop lin3e525_tick lin3e775_base lin3e775_seed lin3e775_clock lin3e775_law
 lin3e777_clock lin3e777_path lin3e777_bill lin3e777_child lin3e775_short lin3e775_fit lin3e775_finish lin3e775_walk lin3e38_sz lin3b1_jump
 lin3e20_zone lin3e35_hcr lin3e774_land lin3e774_third lin3r_rules lin3r13_psi.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque KR.
Definition ddSlot P x e a b := (e<=4096)%N /\ contactData P x (sixGap P-e) a b.
End lin3xt9_core.
