From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3b1_jump lin3r19_jump lin3r20_round lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e22_aend.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e29_stop lin3e772_res lin3e35_hcr lin3e774_residue.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition topWord q := blkN q (LpN q-1).
Definition aim w G := (Ev w-Z.of_N (G-2))%Z.
Definition lowering (q:nat) w := (idx w+1)%N.
Definition debit q w := usedFN (FO q t1) (stOf q true (idx w)) (lowering q w).
Lemma top_ok q : (1<=q)%nat ->
 okG (topWord q) /\ length (topWord q)=q /\ idx (topWord q)=LpN q-1 /\ 1<=idx (topWord q).
Proof.
 intro H. destruct q;[lia|]. pose proof (LpN_pos q).
 unfold topWord. rewrite idx_blkN by (rewrite LpN_S;lia).
 split;[apply blk_okG;rewrite LpN_S;lia|]. rewrite blkN_length. rewrite LpN_S. split;lia.
Qed.
Lemma switch_cost q w : (1<=q)%nat -> okG w -> length w=q -> 1<=idx w ->
 let W:=topWord q in let d:=debit q w in
 (Z.of_N d=Ev w-Ev W+scale (S q))%Z /\
 3*lowering q w+cellsW W+1=cellsW w+d.
Proof.
 intros Q K L I W d.
 destruct (top_ok q Q) as (Kw & Lw & X & Iw). fold W in Kw,Lw,X,Iw.
 destruct (okG_blk w K) as (F & A & _). rewrite L in A.
 destruct (stOf_spec q true (idx w) A I) as (_ & _ & _ & R).
 assert (B:lowering q w<=stOf q true (idx w) /\
         stOf q true (idx w)-lowering q w=stOf q false (idx W)).
 { unfold stOf,offR,lowering. cbn [isOdd levF regN N.eqb Pos.eqb]. lia. }
 pose proof (used_psi (FO q t1) _ _ (or_intror eq_refl) R (proj1 B)) as E.
 rewrite (proj2 B),(stOf_psi_G _ _ _ K L I),(stOf_psi_G _ _ _ Kw Lw Iw) in E.
 fold (debit q w) in E. fold d in E. pose proof (Kc_tf q) as C. rewrite p4_NZ in C. fold (scale (S q)) in C.
 split;[lia|]. pose proof (idx3 w F) as T. pose proof (idx3 W (okG_fex _ Kw)) as U.
 rewrite L in T. rewrite Lw in U. pose proof (pow4_L q) as V. fold (scale (S q)) in V.
 unfold lowering. lia.
Qed.
Theorem switch_run q w G :
 let W:=topWord q in let d:=debit q w in
 (1<=q)%nat -> okG w -> length w=q -> 1<=idx w -> 6<=G ->
 (aim w G<= -(5*Z.of_nat q+8))%Z ->
 d+6<=G /\ aim W (G-d)=(aim w G+scale (S q))%Z /\
 3*lowering q w+cellsW W+1=cellsW w+d /\
 forall l n rr,
 cfgR l n (reg true w) (tc t1 *> [S0]^^(N.to_nat G) *> rr) -[tm]->*
 cfgR l (3*N.to_nat (lowering q w)+n) (reg false W) (tc t1 *> [S0]^^(N.to_nat (G-d)) *> rr).
Proof.
 intros W d Q K L I H Neg.
 destruct (top_ok q Q) as (Kw & Lw & X & Iw). fold W in Kw,Lw,X,Iw.
 destruct (switch_cost q w Q K L I) as [C D]. fold W d in C,D.
 assert (B:d+6<=G).
 { pose proof (cellsW_le3 W) as M. pose proof (idx3 W (okG_fex _ Kw)) as U.
   rewrite Lw in M,U. pose proof (pow4_L q) as V. fold (scale (S q)) in V.
   unfold aim in Neg. lia. }
 split;[exact B|]. split;[unfold aim;lia|]. split;[exact D|].
 intros l n rr. destruct (okG_blk w K) as (_ & A & _). rewrite L in A.
 destruct (stOf_spec q true (idx w) A I) as (_ & _ & _ & R).
 assert (J:lowering q w<=stOf q true (idx w) /\
         stOf q true (idx w)-lowering q w=stOf q false (idx W)).
 { unfold stOf,offR,lowering. cbn [isOdd levF regN N.eqb Pos.eqb]. lia. }
 destruct (phi_jump_N (FO q t1) _ _ G l n rr (or_intror eq_refl) R (proj1 J) ltac:(change (d<=G);lia))
  as (m & _ & Y).
 destruct (reg_phi q true w K L I) as [A1 A2]. destruct (reg_phi q false W Kw Lw Iw) as [B1 B2].
 rewrite (proj2 J),A1,A2,B1,B2 in Y. apply multistep_evstep_iff. exists m. exact Y.
Qed.
