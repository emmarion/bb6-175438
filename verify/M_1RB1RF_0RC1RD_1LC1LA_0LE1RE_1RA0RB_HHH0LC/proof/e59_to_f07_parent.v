(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk d18_to_d26_hand e126_to_e133_vlife e12_to_e12_place e17_to_e54_endl e22_to_e57_ev e50_to_e87_run
 e52_to_e52_e2 e93_to_e191_boundary r2_to_r6_sym r_to_t_count s_frame_to_shed.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e59_chain.
Import lin3e25_body lin3e51_wakef lin3e54_endl.
Lemma Fin_fzB p r : Fin r -> Fin (fzB p r).
Proof. intro H. rewrite <- fzcellsW_eq. apply Fin_app. exact H. Qed.
End lin3e59_chain.

Module lin3f07_parent.
Import lin3e12_place Znumtheory Zpow_facts lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d24_leftend lin3d25_train lin3d27_death lin3d38_level0
 lin3e25_body lin3c3_marker lin3b1_jump lin3e107_cfold lin3e136_fs lin3e52_even lin3e51_blife lin3e59_chain lin3e23_body lin3e51_wakef lin3w_wipe
 lin3w_episodes lin3e93_sweep.
Local Open Scope nat_scope.
Definition parentOK (Kp:list nat) (q sp:nat) (U:list nat) : Prop :=
 Forall (le 2) Kp /\ 2<=q /\ sp<=2*Lp q /\ Forall (fun x=>x<=1) U /\
 lin3e52_even.fwK Kp=enc (2::U++[1]) /\ phiO q sp=2::U++[0].
Definition lowL (KK:list nat) : side := ls 0inf (KK++lin3d24_leftend.KA).
Definition pinched (q sp np:nat) (KK:list nat) (g:nat) (X:side) : Q*tape :=
 lin3d38_level0.Barr0 (retS (lin3e51_blife.dstk (q-1)++[2;6+3*sp+(3+np)]++KK)
   (rs [T0] ([S1] *> [S0]^^g *> X))).
Definition gapEq (q sp GG g:nat) : Prop :=
 GG+lin3e51_blife.clO q sp=3*sp+21+8*Lp (q-1)+4*(q-1)+g.
Lemma parent_run Kp q sp np U KK GG g X :
 parentOK Kp q sp U -> Forall (le 2) KK -> gapEq q sp GG g ->
 cfgR (lowL KK) np (lin3e52_even.fwK Kp) ([S0]^^(2+GG) *> X) -[tm]->+ pinched q sp np KK g X.
Proof.
 intros (HKp & Hq & Hsp & HU & EX & EPh) HKK HG. unfold pinched,lowL.
 rewrite EX.
 replace ([S0]^^(2+GG) *> X) with ([S0;S0] *> [S0]^^GG *> X) by reflexivity.
 eapply evstep_progress_trans;[exact (last_round U _ np _ HU)|].
 rewrite <-EPh.
 eapply evstep_progress_trans;[exact (parent_life q sp (3+np) _ GG g X Hq Hsp HG)|].
 set (m:=6+3*sp+(3+np)).
 change (lin3s_frame.CHr (ls (ls 0inf (KK++lin3d24_leftend.KA)) [2;m]) (lin3e51_blife.dstk (q-1)) [T1] ([S1] *> [S0]^^g *> X))
   with (lin3w_wipe.CHr (ls (ls 0inf (KK++lin3d24_leftend.KA)) [2;m]) (lin3e51_blife.dstk (q-1)) [T1] ([S1] *> [S0]^^g *> X)).
 unfold lin3w_wipe.CHr. rewrite <-!lin3s3_vdesc.ls_app4.
 replace ((lin3e51_blife.dstk (q-1)++[2;m])++KK++lin3d24_leftend.KA)
   with ([]++((lin3e51_blife.dstk (q-1)++[2;m])++KK)++lin3d24_leftend.KA)
   by (cbn [app];rewrite <-!app_assoc;reflexivity).
 replace (lin3e51_blife.dstk (q-1)++[2;m]++KK) with ([]++(lin3e51_blife.dstk (q-1)++[2;m])++KK)
   by (cbn [app];rewrite <-!app_assoc;reflexivity).
 rewrite lin3s3_vdesc.ls_app4.
 apply (walk_outX [] ((lin3e51_blife.dstk (q-1)++[2;m])++KK) [T1]);[|reflexivity].
 cbn [app]. rewrite <-app_assoc. apply Forall_app. split;[apply lin3e52_even.dstk_ge2|].
 constructor;[lia|]. constructor;[unfold m;lia|exact HKK].
Qed.
Theorem parent_resumes Kp q sp np U KK Ktop W V r GG g :
 parentOK Kp q sp U -> Forall (le 2) KK -> gapEq q sp GG g ->
 Forall (le 2) Ktop -> lin3w_wipe.startsPO' W=true ->
 fold_left (fun W t=>wstep t W) Ktop W=repeat Tp (3+GG)++V ->
 lin3w_wipe.CHr (lowL KK) (Ktop++Kp++[O;np]) W r -[tm]->+ pinched q sp np KK g (rs V r).
Proof.
 intros OK HKK HG HT HW EF.
 eapply evstep_progress_trans;
   [exact (lin3w_wipe.resume_parent (lowL KK) np Kp Ktop W r HT (proj1 OK) HW)|].
 rewrite fold_left_app,EF.
 change (repeat Tp (3+GG)++V) with ([Tp]++(repeat Tp (2+GG)++V)).
 rewrite lin3e52_even.fw_tail by discriminate. fold (lin3e52_even.fwK Kp).
 assert (E:lin3w_wipe.cfgr (lowL KK) np (lin3e52_even.fwK Kp++repeat Tp (2+GG)++V) r=
           cfgR (lowL KK) np (lin3e52_even.fwK Kp) ([S0]^^(2+GG) *> rs V r)).
 { unfold lin3w_wipe.cfgr,cfgR,lin3w_wipe.CHr,lin3s_frame.CHr.
   rewrite !rs_app,lin3w_episodes.rs_rep_nil. reflexivity. }
 rewrite E. exact (parent_run Kp q sp np U KK GG g (rs V r) OK HKK HG).
Qed.
Lemma blank_return Kp q sp np U KK X GG g :
 parentOK Kp q sp U -> Forall (le 2) KK -> gapEq q sp GG g ->
 lin3w_wipe.CHr (lowL KK) (Kp++[O;np]) (repeat Tp (3+GG)) X -[tm]->+ pinched q sp np KK g X.
Proof.
 intros OK HKK HG.
 exact (parent_resumes Kp q sp np U KK [] (repeat Tp (3+GG)) [] X GG g OK HKK HG
   (Forall_nil _) eq_refl (eq_sym (app_nil_r _))).
Qed.
Definition deadTail (w:nat) (r:side) : side := rs (T1::T0::repeat Tp w) r.
Lemma death_return Kp q sp np U KK Y w r GG g :
 parentOK Kp q sp U -> Forall (le 2) KK -> gapEq q sp GG g -> Y=5+GG ->
 ls (ls (lowL KK) (Kp++[O;np])) [2;Y] {{C}}> [S1;S0] *> [S0]^^(S w) *> r -[tm]->+
 pinched q sp np KK g (deadTail w r).
Proof.
 intros OK HKK HG ->.
 assert (E:ls (ls (lowL KK) (Kp++[O;np])) [2;5+GG] {{C}}> [S1;S0] *> [S0]^^(S w) *> r=
   lin3w_wipe.CHr (lowL KK) ([2;5+GG]++Kp++[O;np]) (repeat Tp (S w)) r).
 { unfold lin3w_wipe.CHr. rewrite (lin3s3_vdesc.ls_app4 (lowL KK) [2;5+GG] (Kp++[O;np])),lin3w_episodes.rs_rep_nil. reflexivity. }
 rewrite E.
 apply (parent_resumes Kp q sp np U KK [2;5+GG] (repeat Tp (S w)) (T1::T0::repeat Tp w) r GG g OK HKK HG).
 - constructor;[lia|]. constructor;[lia|constructor].
 - reflexivity.
 - reflexivity.
Qed.
Lemma Fin_deadTail w r : lin3e25_body.Fin r -> lin3e25_body.Fin (deadTail w r).
Proof. intro F. unfold deadTail. rewrite rs_flat. apply lin3e25_body.Fin_app. exact F. Qed.
Definition endOK (st:sst) : Prop :=
 match st with
 | (_,[],q,Fv) => 2<=q /\ (12*Z.of_nat q<=Fv)%Z
 | (_,[h],q,Fv) => 2<=q /\ (12*Z.of_nat q<=Fv+Z.of_nat h*p4 (S q))%Z
 | _ => False
 end.
Definition endGap (st:sst) : Z :=
 match st with
 | (KV,[],q,Fv) => Fv-4*Z.of_nat q
 | (k,[],q,Fv) => Fv-4*Z.of_nat q-4-Z.of_nat (tlen (kT k))
 | (k,_,q,Fv) => Fv+p4 (S q)-4*Z.of_nat q+tofs k-2
 end%Z.
Definition endTail (st:sst) : side :=
 match st with
 | (KV,[],q,_) => lin3e52_even.fzV q 0inf
 | (k,[],q,_) => lin3e51_wakef.fzB (q-1) (tc (kT k) *> 0inf)
 | (KE,_,q,_) => deadTail (6*Lp (q-1)) (trainR (lin3e51_wake.dts (q-1)) (lin3e50_btrain.Db *> 0inf))
 | (KV,_,q,_) => deadTail (6*Lp (q-1)) (trainR (lin3e51_wake.dts (q-1)) (lin3e126_dv.Dv *> 0inf))
 | (K1,_,q,_) => deadTail (6*Lp (q-1))
     (trainR (lin3e12_place.dtr (q-1)) (mk6 *> [S0]^^6 *> lin3d27_death.Ddeath *> 0inf))
 end.
Lemma Fin_endTail st : lin3e25_body.Fin (endTail st).
Proof.
 destruct st as [[[k H] q] Fv].
 assert (A:lin3e25_body.Fin (lin3e51_wakef.fzB (q-1) (tc (kT k) *> 0inf))).
 { apply lin3e59_chain.Fin_fzB. apply lin3e25_body.Fin_app. exact (lin3e25_body.Fin_den []). }
 assert (B:forall T D,lin3e25_body.Fin (deadTail (6*Lp (q-1)) (trainR T (D *> 0inf)))).
 { intros T D. apply Fin_deadTail. apply lin3e25_body.Fin_trainR.
   apply lin3e25_body.Fin_app. exact (lin3e25_body.Fin_den []). }
 assert (B1:lin3e25_body.Fin (deadTail (6*Lp (q-1))
     (trainR (lin3e12_place.dtr (q-1)) (mk6 *> [S0]^^6 *> lin3d27_death.Ddeath *> 0inf)))).
 { apply Fin_deadTail. apply lin3e25_body.Fin_trainR. apply (lin3e25_body.Fin_app mk6).
   apply lin3e25_body.Fin_pow. apply lin3e25_body.Fin_app. exact (lin3e25_body.Fin_den []). }
 destruct k,H as [|h H];cbn [endTail];
  try exact A;try apply B;try exact B1;apply lin3e53_q3.Fin_fzV.
Qed.
Theorem end_return s obj len st W G n Kp q sp np U KK GG g :
 Rep s W G -> StepOKC s obj len st -> endOK st ->
 parentOK Kp q sp U -> Forall (le 2) KK -> gapEq q sp GG g ->
 (Z.of_nat (3+GG)=Z.of_nat (n+clS s W+N.to_nat G+len)+endGap st)%Z ->
 cfgS s W (ls (lowL KK) (Kp++[O;np])) n ([S0]^^(N.to_nat G) *> obj 0inf) -[tm]->+
 pinched q sp np KK g (endTail st).
Proof.
 intros HR HS HE OK HKK HG EZ.
 destruct st as [[[k H] qc] Fv]. destruct H as [|h [|h2 H]];cbn [endOK] in HE;[| |contradiction].
 - destruct HE as [Hq HF]. destruct k.
   + destruct (freeze_P_blank s obj len qc Fv Hq KE ltac:(discriminate) HS HF W G HR
       (lowL KK) (Kp++[O;np]) n) as (Zc & Run & Eq).
     cbn [endGap] in EZ. assert (EZc:Zc=3+GG) by lia. subst Zc.
     eapply progress_trans;[exact Run|].
     exact (blank_return Kp q sp np U KK _ GG g OK HKK HG).
   + destruct (freeze_P_blank s obj len qc Fv Hq K1 ltac:(discriminate) HS HF W G HR
       (lowL KK) (Kp++[O;np]) n) as (Zc & Run & Eq).
     cbn [endGap] in EZ. assert (EZc:Zc=3+GG) by lia. subst Zc.
     eapply progress_trans;[exact Run|].
     exact (blank_return Kp q sp np U KK _ GG g OK HKK HG).
   + destruct (freeze_V_blank s obj len qc Fv Hq HS HF W G HR
       (lowL KK) (Kp++[O;np]) n) as (Zc & Run & Eq).
     cbn [endGap] in EZ. assert (EZc:Zc=3+GG) by lia. subst Zc.
     eapply progress_trans;[exact Run|].
     exact (blank_return Kp q sp np U KK _ GG g OK HKK HG).
 - destruct HE as [Hq HF]. destruct k.
   + destruct (death_E_blank s obj len qc Fv Hq h HS HF W G HR (ls (lowL KK) (Kp++[O;np])) n)
       as (Y & Run & Eq).
     cbn [endGap tofs] in EZ.
     eapply evstep_progress_trans;[exact Run|].
     exact (death_return Kp q sp np U KK Y (6*Lp (qc-1)) _ GG g OK HKK HG ltac:(lia)).
   + destruct (death_1_blank s obj len qc Fv Hq h HS HF W G HR (ls (lowL KK) (Kp++[O;np])) n)
       as (Y & Run & Eq).
     cbn [endGap tofs] in EZ.
     eapply progress_trans;[exact Run|].
     rewrite (Nat.add_comm (6*Lp (qc-1)) 2).
     exact (death_return Kp q sp np U KK Y (6*Lp (qc-1)) _ GG g OK HKK HG ltac:(lia)).
   + destruct (death_V_blank s obj len qc Fv Hq h HS HF W G HR (ls (lowL KK) (Kp++[O;np])) n)
       as (Y & Run & Eq).
     cbn [endGap tofs] in EZ.
     eapply evstep_progress_trans;[exact Run|].
     exact (death_return Kp q sp np U KK Y (6*Lp (qc-1)) _ GG g OK HKK HG ltac:(lia)).
Qed.
End lin3f07_parent.
