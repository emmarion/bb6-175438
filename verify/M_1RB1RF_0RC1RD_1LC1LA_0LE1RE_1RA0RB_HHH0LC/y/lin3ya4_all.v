(* lin3ya4_all, by hand (stage lin3ya4): THE CHILD CHECKER, all parts, and WHAT THE OLD MERGED CHECKER ACCEPTS ON THE CHILD ROUTE IT ACCEPTS.
   kidW : kidG with every stop, or the root behind the shorter child, or the zero-date row two.  One orR argument for lin3ya1's list: kidW_kid, kidW_reg.
   kids_in : lin3xu1_reg.allM6 at every level 0 mod 4 -> kidW, or the base freeR.  (The branches of lin3xs3_reg.allR9 are the base's own: lin3ya0_old.incl_allR9.)
   No level, no step bound. *)
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3e221_loop lin3xh0_reg lin3xs4_reg lin3ya0_free lin3ya4_prod lin3ya4_stops lin3ya4_shortg lin3ya4_zero lin3ya4_incl.
From L3 Require lin3ya0_width lin3ya0_old lin3xs4_over lin3xu1_reg lin3xu1_kid lin3xu1_prod lin3xt1_kid lin3xt7_reg lin3exv_reg lin3exk_levels lin3xs3_reg lin3xs9_l324 lin3xt1_l356.
Local Open Scope nat_scope.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Definition kidW : nat->nat->anyLevel->bool := orR (kidAny allS) (orR (shortAny missAll lin3exk_levels.shortT) (zeroAny wideZ)).
Theorem kidW_kid : kidSoundF kidW. Proof. exact (orR_kid _ _ (kidAny_kid _ all_sound) (orR_kid _ _ (shortAny_kid _ _ miss_all short_root) (zeroAny_kid _ wide_zero))). Qed.
Theorem kidW_reg : regSoundF kidW. Proof. exact (orR_reg _ _ (kidAny_reg _) (orR_reg _ _ (shortAny_reg _ _) (zeroAny_reg _))). Qed.
Lemma old_all n0 z t : kidAny oldS n0 z t=true -> kidW n0 z t=true.
Proof. intro H. apply orR_new. refine (kidAny_keep oldS allS n0 z t _ H). intros fi s Q E. exact (orK_new _ _ _ _ _ _ E). Qed.
End WidthS.
Section Old.
Local Existing Instance lin3ya0_width.w1024.
Theorem kids_in n0 z t : lin3xu1_reg.allM6 n0 z t=true -> level (S n0) mod 4=0 -> orR kidW freeR n0 z t=true.
Proof.
 intros H M. unfold lin3xu1_reg.allM6,lin3xu1_reg.sixOver,lin3xu1_reg.prodLast,lin3xu1_reg.kidLast in H.
 assert (Bs:lin3xs3_reg.allR9 n0 z t=true -> orR kidW freeR n0 z t=true) by (intro B;exact (orR_keep _ _ _ _ _ (lin3ya0_old.incl_allR9 _ _ _ B))).
 destruct (lin3exv_reg.fourOver _ n0 z t) eqn:F.
 - clear H. unfold lin3exv_reg.fourOver,lin3xt7_reg.stripOver,lin3xt1_kid.hgOver in F. destruct t as [r|r|r];[|exact (Bs F)|exact (Bs F)].
   destruct (lin3exv_reg.occThreeT n0 z r) eqn:E1;[destruct (lin3exv_reg.occ_three_route _ _ _ E1 M)|]. destruct (lin3exv_reg.zeroLevelS n0 z r) eqn:E2;[destruct (lin3exv_reg.zeroS_route _ _ _ E2 M)|].
   destruct (lin3exv_reg.kidS n0 z r) eqn:E3;[exact (orR_new kidW freeR n0 z (Reg r) (orR_keep (kidAny allS) _ n0 z (Reg r) (orR_keep (shortAny missAll lin3exk_levels.shortT) (zeroAny wideZ) n0 z (Reg r) (old_kidS _ _ _ E3))))|].
   destruct (lin3xt7_reg.occAnyT n0 z r) eqn:E4;[destruct (lin3xt7_reg.occ_any_route _ _ _ E4 M)|]. destruct (lin3xt7_reg.fullRootT n0 z r) eqn:E5;[destruct (lin3xt7_reg.full_root_route _ _ _ E5 M)|].
   destruct (lin3xt1_kid.kidHG n0 z r) eqn:E6;[exact (orR_new kidW freeR n0 z (Reg r) (old_all n0 z (Reg r) (old_prodM _ _ _ (lin3xu1_kid.keep_HG _ _ _ E6))))|exact (Bs F)].
 - destruct (lin3xu1_reg.kidAny n0 z t) eqn:K;[|destruct (lin3xu1_prod.any_routeM _ _ _ H M)].
   destruct t as [r|r|r];cbn [lin3xu1_reg.kidAny] in K;try discriminate K. exact (orR_new kidW freeR n0 z (Reg r) (old_all n0 z (Reg r) (old_prodM _ _ _ K))).
Qed.
(* controls 324 and 356 from it *)
Theorem merged324 : orR kidW freeR 319 317 (Reg lin3xs9_l324.table)=true. Proof. exact (kids_in _ _ _ (lin3xu1_reg.keep_firstT _ _ _ lin3xs9_l324.checked) eq_refl). Qed.
Theorem merged356 : orR kidW freeR 351 349 (Reg lin3xt1_l356.table)=true. Proof. exact (kids_in _ _ _ (lin3xu1_reg.keep_kidHG _ _ _ lin3xt1_l356.checked) eq_refl). Qed.
End Old.
