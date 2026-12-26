(* lin3ya1_incl (stage lin3ya1, by hand): WHAT THE OLD MERGED CHECKERS ACCEPT, THE LISTS ACCEPT, at 1024 bits, for ALL tables.
   lines_in : allLM6 (lin3xu1), hence every line table any older merged checker took.
   regs_in  : allM6 at every level that is not 0 mod 4 (pinch and fold): occThreeT, occAnyT, fullRootT, zeroLevelS, the products, the base.  Its child branches do not speak of these levels.
   accept335, accept287, accept274: stored tables of known levels, taken over, not evaluated again.  No level, no step bound. *)
From BusyCoq Require BB62.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3e221_loop lin3y03_num lin3y03_level lin3w48_fast lin3xs4_reg lin3xh0_reg lin3ya0_width lin3ya0_free lin3ya3_prod lin3ya3_swap lin3ya1_tests lin3ya1_wide lin3ya1_all.
From L3 Require lin3ya1_cond lin3xu1_line lin3xm9_wide lin3xu1_t335 lin3xu1_reg lin3xu1_prod lin3xt7_reg lin3xt7_root lin3xt7_c274 lin3xt7_c287 lin3xs1_l287 lin3xp7_l274 lin3exv_reg lin3exv_num lin3xt1_kid lin3xi2_reg lin3xi2_pass lin3xg0_reg lin3y04_switch lin3ex4_pass lin3xs4_over lin3ya3_incl lin3ya1_rows lin3ya8_z_xt7_root lin3xu1_four lin3ya3_z_xu1_four lin3ya0_z_w48_fast lin3ya0_eq0 lin3xs3_reg.
Local Open Scope nat_scope.
Local Existing Instance w1024.
(* 1. the line *)
Theorem lines_in N t : lin3xu1_line.allLM6 N t=true -> checkL w1024 N t=true.
Proof.
 intro H. unfold lin3xu1_line.allLM6,lin3xu1_line.lineLast in H. destruct (lin3xm9_wide.allL4 N t) eqn:E;[exact (old_inL N t E)|]. destruct t as [r|r];cbn [lin3xu1_line.lineAny] in H;[|discriminate H].
 exact (prod_inL w1024 N _ (lin3ya3_incl.incl_lineProdM N r H)).
Qed.
(* 2. the parts *)
Lemma num_in n0 z r : sizeT (level (S n0)) z r=true -> numC (level (S n0)) z (lin3xs4_over.prodOf r)=true /\ Nat.leb 3 (length (gCut r))=true.
Proof. intro H. unfold sizeT in H. do 7 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). split;[|exact A0]. unfold numC. cbn [lin3xs4_over.prodOf pC]. rewrite H,A5,A3. reflexivity. Qed.
Lemma one_in n0 s Q : lin3xs4_reg.oneStop n0 s Q=true -> oneW n0 s Q=true.
Proof. intro H. rewrite <-lin3ya3_incl.same_one in H. apply orS_new. exact (orS_keep oddS _ _ _ _ (orS_new _ fullS _ _ _ H)). Qed.
Lemma stopR_one n0 s Q : lin3ex4_pass.stopR (level (S n0)) s=true -> stopT (level (S n0)) s Q=true -> oneW n0 s Q=true.
Proof.
 intros R T. apply one_in. unfold lin3xs4_reg.oneStop. cbv zeta. assert (B:bandK s=false).
 { unfold lin3ex4_pass.stopR in R. destruct (Nat.eqb (level (S n0) mod 4) 2);[destruct s;try discriminate R;reflexivity|]. destruct (Nat.eqb (level (S n0) mod 4) 3);[destruct s;try discriminate R;reflexivity|discriminate R]. }
 rewrite B,R,T. reflexivity.
Qed.
Lemma rootOcc_in k C : lin3xt7_root.rootOccT k C=true -> lin3ya8_z_xt7_root.rootOccT k C=true.
Proof. unfold lin3xt7_root.rootOccT,lin3ya8_z_xt7_root.rootOccT,lin3xt7_root.dateT,lin3ya8_z_xt7_root.dateT,lin3xt7_root.occUpT,lin3ya8_z_xt7_root.occUpT. sw0. exact (fun H=>H). Qed.
Lemma rootFull_in k C : lin3xt7_root.rootFullT k C=true -> lin3ya8_z_xt7_root.rootFullT k C=true.
Proof. unfold lin3xt7_root.rootFullT,lin3ya8_z_xt7_root.rootFullT,lin3xt7_root.dateT,lin3ya8_z_xt7_root.dateT. sw0. exact (fun H=>H). Qed.
Lemma level_in k z X F U2 U3 U4 us : lin3w48_fast.levelF k z X F U2 U3 U4 us=true -> @lin3ya0_z_w48_fast.levelF w1024 k z X F U2 U3 U4 us=true.
Proof. unfold lin3w48_fast.levelF,lin3ya0_z_w48_fast.levelF. cbv zeta. sw0. intro H. apply both in H. destruct H as (A & B). rewrite A. exact (lin3ya3_incl.incl_up _ _ _ _ _ _ B). Qed.
Lemma paid_in k z r : Nat.leb 3 (length (gCut r))=true -> gW r=Paid -> lin3y03_level.rowsT k z r=true -> rowsW k z ((gC r-12)/4) (lin3xs4_over.prodOf r)=true.
Proof.
 intros L W H. apply (lin3ya1_rows.paid_rows k z r L W). unfold lin3y03_level.rowsT in H. cbv zeta in H. rewrite W in H. apply both in H. destruct H as (A & B). rewrite A. exact (level_in _ _ _ _ _ _ _ _ B).
Qed.
Lemma prodTW_use n0 z r : numC (level (S n0)) z (lin3xs4_over.prodOf r)=true -> oneW n0 (gS r) (gQ r)=true ->
 lin3ya3_z_xu1_four.partsM n0 z true (lin3xs4_over.prodOf r)=true \/ wideP n0 z (lin3xs4_over.prodOf r)=true -> prodTW n0 z (Reg r)=true.
Proof.
 intros N O P. unfold prodTW. cbn [prodAnyW]. unfold prodW. cbv zeta. rewrite N. cbn [lin3xs4_over.prodOf pS pQ]. rewrite O.
 destruct P as [P|P];change (pS (lin3xs4_over.prodOf r)) with (gS r) in *;fold (lin3xs4_over.prodOf r);[rewrite P;reflexivity|]. destruct (lin3ya3_z_xu1_four.partsM n0 z true (lin3xs4_over.prodOf r));[reflexivity|exact P].
Qed.
(* 3. lin3xt7's and lin3exv's branches *)
Lemma common_in n0 z r rt : lin3ex4_pass.stopR (level (S n0)) (gS r)=true -> lin3xt7_reg.paidW r=true -> lin3xt7_reg.commonR n0 z rt r=true ->
 numC (level (S n0)) z (lin3xs4_over.prodOf r)=true /\ oneW n0 (gS r) (gQ r)=true /\ rt=true /\ snd (pTwo (lin3xs4_over.prodOf r))=SPaid /\ rowsW (level (S n0)) z ((gC r-12)/4) (lin3xs4_over.prodOf r)=true.
Proof.
 intros R P H. apply lin3xt7_reg.paid_w in P. unfold lin3xt7_reg.commonR in H. cbv zeta in H. apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (Sz & St).
 destruct (num_in n0 z r Sz) as (N & L). split;[exact N|]. split;[exact (stopR_one n0 _ _ R St)|]. split;[exact Ro|]. split;[unfold lin3xs4_over.prodOf,lin3xs4_over.secK;rewrite P;reflexivity|exact (paid_in _ z r L P Rw)].
Qed.
Theorem occAny_in n0 z r : lin3xt7_reg.occAnyT n0 z r=true -> prodTW n0 z (Reg r)=true.
Proof.
 intro H. unfold lin3xt7_reg.occAnyT in H. cbv zeta in H. apply both in H. destruct H as (H & T). apply both in H. destruct H as (H & D). apply both in H. destruct H as (P & R).
 destruct (common_in n0 z r _ R P T) as (N & O & Ro & K & Rw). apply (prodTW_use n0 z r N O). right. unfold wideP. cbv zeta. rewrite K. change (pC (lin3xs4_over.prodOf r)) with (gC r). rewrite D,(rootOcc_in _ _ Ro),Rw. destruct (lin3ya8_z_xt7_root.rootFullT _ _);reflexivity.
Qed.
Theorem fullRoot_in n0 z r : lin3xt7_reg.fullRootT n0 z r=true -> prodTW n0 z (Reg r)=true.
Proof.
 intro H. unfold lin3xt7_reg.fullRootT in H. cbv zeta in H. apply both in H. destruct H as (H & T). apply both in H. destruct H as (P & R).
 destruct (common_in n0 z r _ R P T) as (N & O & Ro & K & Rw). apply (prodTW_use n0 z r N O). right. unfold wideP. cbv zeta. change (pC (lin3xs4_over.prodOf r)) with (gC r). rewrite (rootFull_in _ _ Ro). exact Rw.
Qed.
Theorem occThree_in n0 z r : lin3exv_reg.occThreeT n0 z r=true -> prodTW n0 z (Reg r)=true.
Proof. intro H. exact (occAny_in n0 z r (lin3xt7_reg.keep_occ_three n0 z r H)). Qed.
Lemma stopZ_one n0 z r : lin3xi2_reg.stopZ n0 z r=true -> oneW n0 (gS r) (gQ r)=true.
Proof.
 intro H. unfold lin3xi2_reg.stopZ in H. cbv zeta in H. match type of H with (if ?b then _ else _)=true => destruct b eqn:G end.
 - apply both in G. destruct G as (G & Lf). apply both in G. destruct G as (M & Gp). apply orS_keep. unfold freeS. rewrite lin3ya3_incl.same_one. unfold lin3xs4_reg.oneStop,lin3xs4_reg.pinchStop. cbv zeta. cbn [bandK].
   unfold modT in M. change (m2 (level (S n0))) with (Nat.eqb (level (S n0) mod 4) 2). rewrite M,Gp,Lf.
   repeat match goal with |- (if ?b then true else _)=true => destruct b;[reflexivity|] end. reflexivity.
 - apply both in H. destruct H as (R & T). apply (stopR_one n0 _ _);[|exact T]. unfold lin3xi2_pass.stopRB in R. unfold lin3ex4_pass.stopR.
   destruct (Nat.eqb (level (S n0) mod 4) 2);[destruct (gS r);try discriminate R;reflexivity|]. destruct (Nat.eqb (level (S n0) mod 4) 3);[destruct (gS r);try discriminate R;reflexivity|discriminate R].
Qed.
Lemma rootT_in k r C : lin3y03_num.rootT k r C=true -> lin3ya0_z_y03_num.rootT k r C=true. Proof. sw0. exact (fun H=>H). Qed.
Theorem zeroS_in n0 z r : lin3exv_reg.zeroLevelS n0 z r=true -> prodTW n0 z (Reg r)=true.
Proof.
 intro H. unfold lin3exv_reg.zeroLevelS in H. cbv zeta in H. apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (H & St). apply both in H. destruct H as (B & Sz).
 destruct (num_in n0 z r Sz) as (N & L). apply (prodTW_use n0 z r N (stopZ_one n0 z r St)). left.
 unfold lin3exv_reg.rowS in Rw. cbv zeta in Rw. apply both in Rw. destruct Rw as (Rw & Re). apply both in Rw. destruct Rw as (Rw & Zr). apply both in Rw. destruct Rw as (W & Fr).
 assert (W':gW r=Low2) by (destruct (gW r);try discriminate W;reflexivity). rewrite <-lin3ya3_incl.same_row in Zr.
 destruct (lin3ya1_rows.zero_rows (level (S n0)) z r L W' Fr Zr (lin3ya3_incl.incl_rest _ _ _ _ _ _ _ Re)) as (K & Z2).
 unfold lin3ya3_z_xu1_four.partsM. cbv zeta. rewrite K. unfold lin3ya3_z_xu1_four.zeroPartM. change (pC (lin3xs4_over.prodOf r)) with (gC r). change (pR (lin3xs4_over.prodOf r)) with (gR r). rewrite (rootT_in _ _ _ Ro).
 unfold lin3xi2_reg.rootZ in B. assert (Pl:plainR (gR r)=true) by (destruct (gR r);try discriminate B;reflexivity). rewrite Pl. exact Z2.
Qed.
(* 4. THE MERGED CHECKER, pinch and fold *)
Theorem regs_in n0 z t : lin3xu1_reg.allM6 n0 z t=true -> level (S n0) mod 4<>0 -> checkR w1024 n0 z t=true.
Proof.
 intros H M. unfold lin3xu1_reg.allM6,lin3xu1_reg.sixOver,lin3xu1_reg.prodLast,lin3xu1_reg.kidLast in H.
 destruct (lin3exv_reg.fourOver _ n0 z t) eqn:F.
 - clear H. unfold lin3exv_reg.fourOver,lin3xt7_reg.stripOver,lin3xt1_kid.hgOver in F. destruct t as [r|r|r];[|exact (old_inR _ _ _ F)|exact (old_inR _ _ _ F)].
   destruct (lin3exv_reg.occThreeT n0 z r) eqn:E1;[exact (orR_new _ _ _ _ _ (occThree_in _ _ _ E1))|]. destruct (lin3exv_reg.zeroLevelS n0 z r) eqn:E2;[exact (orR_new _ _ _ _ _ (zeroS_in _ _ _ E2))|].
   destruct (lin3exv_reg.kidS n0 z r) eqn:E3;[destruct (M (lin3exv_reg.kidS_route _ _ _ E3))|].
   destruct (lin3xt7_reg.occAnyT n0 z r) eqn:E4;[exact (orR_new _ _ _ _ _ (occAny_in _ _ _ E4))|]. destruct (lin3xt7_reg.fullRootT n0 z r) eqn:E5;[exact (orR_new _ _ _ _ _ (fullRoot_in _ _ _ E5))|].
   destruct (lin3xt1_kid.kidHG n0 z r) eqn:E6;[destruct (M (lin3xt1_kid.hg_route _ _ _ E6))|exact (old_inR _ _ _ F)].
 - destruct (lin3xu1_reg.kidAny n0 z t) eqn:K;[destruct (M (lin3xu1_reg.kid_route _ _ _ K))|exact (prod_inR w1024 n0 z t (lin3ya3_incl.incl_prodAnyM _ _ _ H))].
Qed.
(* 5. controls: by inclusion *)
Lemma accept335 : checkR w1024 330 328 (Reg lin3xu1_t335.table)=true. Proof. exact (prod_inR w1024 330 328 _ (lin3ya3_incl.incl_prodAnyM 330 328 _ lin3xu1_t335.product)). Qed.
Lemma accept287 : @prodTW w1024 282 280 (Reg lin3xs1_l287.table)=true. Proof. exact (fullRoot_in _ _ _ lin3xt7_c287.ctl287). Qed.
Lemma accept274 : @prodTW w1024 269 267 (Reg lin3xp7_l274.table)=true. Proof. exact (occAny_in _ _ _ lin3xt7_c274.ctl274). Qed.
(* 6. as covers: a table of the old merged checkers counts in levels_never / halt_in_open_gap *)
Theorem cover_regM6 k t : k mod 4=2 \/ k mod 4=3 -> 9<=k -> lin3xu1_reg.allM6 (k-5) (k-7) t=true -> lin3ya1_cond.coverP checkR checkL k.
Proof.
 intros M K H. unfold lin3ya1_cond.coverP. destruct (Nat.eqb_spec (k mod 4) 1) as [E|_];[exfalso;clear - M E;lia|]. exists 1024%Z,t. apply (regs_in _ _ _ H).
 replace (level (S (k-5))) with k by (unfold level;clear - K;lia). clear - M. lia.
Qed.
Theorem cover_lineM6 k t : k mod 4=1 -> lin3xu1_line.allLM6 (k-4) t=true -> lin3ya1_cond.coverP checkR checkL k.
Proof. intros M H. unfold lin3ya1_cond.coverP. rewrite M. exists 1024%Z,t. exact (lines_in _ _ H). Qed.
