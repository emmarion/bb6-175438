(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e131_to_f79_base e136_to_e608_balance b2_to_s3_walk d18_to_d26_hand e107_to_e472_return e111_conv_to_int e17_to_e54_endl
 e22_to_e57_ev e52_to_e52_e2 e93_to_e191_boundary r2_to_r6_sym r_to_t_count.
From L3 Require lin3e126_frz2 e54_to_e90_res lin3e131_tgw lin3e51_vbf.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e59_chain.
Import lin3e25_body lin3e51_wakef lin3e54_endl.
Lemma Fin_fzB p r : Fin r -> Fin (fzB p r).
Proof. intro H. rewrite <- fzcellsW_eq. apply Fin_app. exact H. Qed.
End lin3e59_chain.

Module lin3f07_parent.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c1_entry lin3b1_jump lin3e17_any lin3e82_word lin3e90_dig lin3e51_wakef lin3e58_hand
 lin3e93_sweep lin3e107_cfold lin3e123_tg lin3e136_fs lin3e136_gap lin3e111_marg lin3d25_train lin3d28_dd.
Local Open Scope nat_scope.
(* A frozen word wakes when a register reaches it. Its own register then
   runs on what lies behind, above the stack of the first one. *)
Lemma wake_own p Y D K : 2<=p -> Tp::T1::Y=enc (phiO (p-1) (2*Lp (p-1)-2)) ->
 sweepE [3] (enc D)=End (stkL (0::K)) -> forall l n r,
 cfgR l n (enc (2::D)) (tc t1 *> rs (T1::Y) (tc t1 *> [S0]^^(hcost p) *> r)) -[tm]->+
 cfgR (ls l (stkL K++[O;3+n])) 2 (enc (phiO (p-1) (2*Lp (p-1)-3))) (tc t1 *> r).
Proof.
 intros Hp EY HS l n r. apply (touch_walk _ _ _ _ _ _ HS).
 eapply evstep_trans;[exact (base2 (base l (3+n)) (stkL K) Y (tc t1 *> [S0]^^(hcost p) *> r))|].
 pose proof (woken_round p Hp) as HR. rewrite <-EY in HR.
 rewrite lin3w_wipe.ls_append. exact (after_gadget _ _ _ _ _ _ r HR).
Qed.
(* The tape behind a register that has ended on blank tape, from the place where it ended: a dead one leaves one more zero. *)
Definition endTail (st:sst) : side :=
 let '(k,Hd,q,_) := st in [S0]^^(length Hd) *> lin3e136_frz.leftBy k (length Hd) (q-2) 0inf.
(* When that register is gone, the first one takes up its stack. *)
Theorem child_ends s obj len st V H K l np GG :
 Rep s V H -> lin3f79_base.StepOKL s obj len st -> endOK st ->
 (Z.of_nat (S GG)=Z.of_nat (2+clS s V+N.to_nat H+len)+endGap st)%Z ->
 cfgS s V (ls l (stkL K++[O;np])) 2 ([S0]^^(N.to_nat H) *> obj 0inf) -[tm]->+
 cfgR l np (enc (2::rev K)) ([S0]^^GG *> endTail st).
Proof.
 intros HR HS HE EZ.
 assert (Go:forall r,lin3t_round.CHr (ls l (stkL K++[O;np])) [] (repeat Tp (S GG)) r -[tm]->* cfgR l np (enc (2::rev K)) ([S0]^^GG *> r)).
 { intro r. rewrite lin3w_wipe.ls_append. unfold lin3t_round.CHr. rewrite lin3w_episodes.rs_rep_nil.
   exact (lin3t_round.walk_soundr _ _ _ (base l np) ([S0]^^GG *> r) (e54_to_e90_res.lin3e90_pair.walk_Tp K) (lin3w_wipe.starts_sPO [Tp] eq_refl)). }
 destruct (blank_end s obj len st HS HE V H HR l (stkL K++[O;np]) 2) as (g & Run & E).
 replace g with GG in Run by lia. eapply progress_evstep_trans;[exact Run|].
 assert (Q:exists p,snd (fst st)=S (S p)) by (destruct st as [[[k [|h [|h2 Hd]]] q] F];cbn in HE |- *;[| |contradiction];exists (q-2);lia).
 destruct Q as (p & Q). destruct st as [[[k Hd] q] F]. cbn [fst snd] in Q. subst q. cbn [endTail]. replace (S (S p)-2) with p by lia.
 destruct Hd as [|h [|h2 Hd]];[exact (Go _)| |contradiction].
 eapply evstep_trans;[exact (lin3t_round.walk_soundr [2;3+GG] (repeat Tp (S (6*Lp (S p)))) (repeat Tp (S GG)++T1::T0::repeat Tp (6*Lp (S p))) _ _ eq_refl
   (lin3w_wipe.starts_sPO (repeat Tp (S _)) eq_refl))|].
 change (lin3e136_frz.leftBy k (length [h]) p 0inf) with (lin3c3_marker.mk6 *> [S0]^^(6*Lp (S p)) *> train (lin3e136_gap.endBy k) (S p) 0 0inf).
 rewrite <-(lin3w_episodes.rs_rep_nil (6*Lp (S p))). unfold lin3t_round.CHr. rewrite rs_app. exact (Go _).
Qed.
(* A contact with a frozen word whose wake is the whole life of the child:
   the woken register runs to blank tape and leaves GG blanks. The parent
   then reads one digit pair more and dies. *)
Theorem parent_dies q I W G p s obj len st V H n l (GG g:nat) :
 let P0:=phiO (p-1) (2*Lp (p-1)-3) in
 2<=p -> Rep (K1,[0],q,I) W G -> bres I=0 -> 2<=q -> (BQ q<=I)%Z ->
 (forall l r,cfgS s V l 2 ([S0]^^(N.to_nat H) *> r)=cfgR l 2 (enc P0) (tc t1 *> [S0]^^(N.to_nat H) *> r)) ->
 Rep s V H -> lin3f79_base.StepOKL s obj len st -> endOK st ->
 (Z.of_nat (S GG)=Z.of_nat (2+clS s V+N.to_nat H+len)+endGap st)%Z ->
 (Z.of_nat GG=4*I+10+p4 (S (S q))+8*Z.of_nat (Lp q)+Z.of_nat g)%Z ->
 exists X, cfgK K1 [0] W l n ([S0]^^(N.to_nat G) *> fzB p (tc t1 *> [S0]^^(hcost p) *> [S0]^^(N.to_nat H) *> obj 0inf)) -[tm]->+
  ls l [2;X] {{C}}> [S1;S0] *> [S0]^^(S (6*Lp q)) *> train Short q g (endTail st) /\
  (Z.of_nat X=Z.of_nat (n+cl K1 [0%nat] W+N.to_nat G)+4*I+p4 (S (S q))-4*Z.of_nat q+8)%Z.
Proof.
 intros P0 Hp HR0 B0 Hq Low Small HR HS HE EZ EG.
 pose proof (BQ_ge q) as Big. pose proof (p4_eq q) as Eq4. pose proof (four_pos q) as Pos. pose proof (four_pos (S (S q))) as Pos2.
 assert (Room:(4*(Z.of_nat (lin3e93_sweep.passes q)+1)+32*Z.of_nat q+46<=BQ q)%Z) by (unfold BQ;rewrite lin3e93_sweep.passes_Z;lia).
 destruct (landingC K1 [0] q I W G HR0 ltac:(unfold lval;rewrite B0;cbn [hv];lia)) as (X0 & NX & LX & EX & EL & j0 & R0).
 unfold lval in EL. rewrite B0 in EX,EL,R0. cbn [hv] in EL.
 destruct (lin3e51_vbf.fzr_split p Hp) as (Y & EY & EF).
 set (child:=tc t1 *> [S0]^^(hcost p) *> [S0]^^(N.to_nat H) *> obj 0inf).
 assert (Life:forall D K l n (r:side),sweepE [3] (enc D)=End (stkL (0::K)) ->
   cfgR l n (enc (2::D)) (tc t1 *> rs (T1::Y) child) -[tm]->+ cfgR l (3+n) (enc (2::rev K)) ([S0]^^(GG+3-3) *> endTail st)).
 { intros D K l0 n0 _ HD. rewrite Nat.add_sub. eapply progress_trans;[exact (wake_own p Y D K Hp EY HD l0 n0 _)|].
   fold P0. rewrite <-Small. exact (child_ends s obj len st V H K l0 (3+n0) GG HR HS HE EZ). }
 destruct (lin3e126_frz2.frozen_t1_law 0 (Nat.le_0_l 1) Y (GG+3) (fun _=>child) (fun _=>endTail st) Life [0] X0 eq_refl ltac:(cbn [length];lia)
   ltac:(lia) ltac:(cbn [length hv];rewrite LX,<-Eq4;lia) ltac:(rewrite LX;lia)) as (Hd1 & Z & k & c & Hh & LH & OZ & LZ & VZ & (Hc & Cells) & Run).
 destruct Hd1 as [|h [|? ?]];[discriminate LH| |discriminate Hh]. apply Nat.leb_le in Hh.
 rewrite LX in LZ,Hc.
 pose proof (R0 l n (fzB p child)) as R0'. pose proof (conserve_K _ _ _ _ _ _ _ _ _ _ (fun l0 r0=>R0 l0 n r0)) as C0. rewrite !lin3e107_cons.len_p1 in C0. set (n1:=j0+n) in *.
 assert (HRZ:Rep (KE,[h],S q,(Eh [h] Z-Z.of_nat (GG-c))%Z) Z (N.of_nat (GG-c))).
 { split;[intro Z1;rewrite Z1 in LZ;discriminate|]. split;[exact LZ|].
   split;[destruct h as [|[|h]];[reflexivity|reflexivity|lia]|lia]. }
 assert (Eg:gdead (S q) (Eh [h] Z-Z.of_nat (GG-c))=Z.of_nat g).
 { unfold gdead. replace (S q-1) with q by lia. lia. }
 destruct (death KE h (S q) _ Z _ ltac:(lia) HRZ ltac:(clear - VZ Hc Low Room Big EX Pos2 Hh EG;nia) ltac:(rewrite Eg;lia) l (3*k+n1) (endTail st)) as (X & RD & EXc).
 rewrite Eg,!Nat2Z.id,Nat2N.id in RD. replace (S q-1) with q in RD by lia.
 exists X. split.
 - eapply evstep_progress_trans;[exact R0'|]. rewrite cfgK_P by discriminate. unfold fzB. rewrite EF.
   eapply evstep_progress_trans;[exact (Run l n1 0inf)|]. rewrite Nat.add_sub. exact RD.
 - unfold cl in EXc,C0 |- *. cbn [isV rin tin kT tofs] in EXc,C0 |- *.
   change (tlen tE) with 0 in *. change (tlen t1) with 1 in *.
   clear - EXc C0 Cells VZ EX EG Hc LZ Big Low Room. lia.
Qed.
End lin3f07_parent.
