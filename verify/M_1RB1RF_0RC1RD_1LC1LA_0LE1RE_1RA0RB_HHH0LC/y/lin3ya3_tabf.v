(* lin3ya3_tabf, by hand (stage lin3ya3): THE FAST FORMS of lin3ya3_tab.rowsA, equal to it.
   rowsAF: one table of powers for the price tests and the paid test, each row's kind picked once (rows_fastA).
   rowsAQ: the same with the fast products of lin3ya0_z_xg8 (rows_quickA); tabAq is the one to compute with (tabA_q, tabA_q).  No level, no step bound. *)
From L3 Require lin3e227_upper lin3e41_fin lin3e41_tow lin3e565_seed lin3e570_ready lin3e570_row lin3ex6_open lin3ex6u_y01h_rows lin3f27_link lin3h05_origin lin3h17_e546_gate lin3h22_values lin3h32_rows lin3i27_grow lin3i31_tower lin3i38_kept lin3x12_guard lin3x17_row lin3x20_guard lin3xg2_free lin3xg2_num lin3xg2_rows lin3xt3_lcut lin3xt3_lrows lin3xt3_level lin3w48_c_y01g_num lin3ya0_width lin3ya7_rest lin3ya8_z_xt0_lkind lin3ya8_z_xt0_lrow lin3ya8_z_xt0_ltab lin3ya8_z_xt3_lnum lin3xe5_rows lin3xt0_ltab.
From Coq Require Import List Arith Lia ZArith NArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e35_kap lin3e41_tow lin3e20_zone lin3y01h_cap lin3ex6u_y01h_free lin3ex6u_base lin3xe5_num lin3ya0_z_xe5_num lin3xf2_num lin3ya0_z_xf2_num lin3xg2_dates lin3xg2_level lin3ya3_rows lin3ya3_kinds.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Local Notation F1 := lin3f27_link.F1.
Local Notation frontOf := lin3xt3_lcut.frontOf.
Local Notation dateOf := lin3xt3_lcut.dateOf.
Local Notation wordOf := lin3xt3_lcut.wordOf.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
From L3 Require lin3ya0_z_w48_fast lin3ya0_z_w48_c_y01g_fast lin3ya0_z_ex6u_fast.
From L3 Require Import lin3ya3_tab.
From L3 Require lin3w48_pow lin3w48_c_w11_tests lin3w48_c_x12_line lin3ya0_z_w48_pow lin3ya0_z_w48_c_w11_tests lin3ya0_z_xb7_cap lin3ya0_z_xf4_cap lin3ya8_z_xt3_lcap lin3xt0_lnum.
From L3 Require lin3xg8_pow lin3xg8_reg lin3xg8_line lin3xg8_more.
From L3 Require Import lin3ya0_z_xg8_pow lin3ya0_z_xg8_reg lin3ya0_z_xg8_line lin3ya0_z_xg8_more lin3ya0_z_xh0_fastgen lin3xg8_tac.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Notation cutLT := lin3ya8_z_xt0_ltab.cutLT.
Local Notation stateT := lin3ya8_z_xt3_lnum.stateT.
Local Notation cutF1 := lin3ya0_z_xe5_num.cutF1.
Lemma all_ext (f g:nat->bool) a : forall i,(forall j,i<=j<i+a -> f j=g j) -> allZ f (List.seq i a)=allZ g (List.seq i a).
Proof.
 induction a as [|a IH];intros i H;[reflexivity|]. cbn [List.seq lin3y01h_cap.allZ]. rewrite (H i ltac:(clear;lia)),(IH (S i));[reflexivity|]. intros j J. apply H. clear - J. lia.
Qed.
Lemma last_ext f g a : forall i fr,(forall j fr0,f j fr0=g j fr0) -> lin3xg2_free.lastG f i a fr=lin3xg2_free.lastG g i a fr.
Proof. induction a as [|a IH];intros i fr H;[reflexivity|]. cbn [lin3xg2_free.lastG]. rewrite H. exact (IH _ _ H). Qed.
Section Tests.
Variables (ka M c:nat) (X m hx qx:Z) (D:list Z).
Definition cutLF (t:lin3w48_fast.ent) (i:nat) (u mu:Z) : bool := if cutF1 X t u mu then true else lin3ya8_z_xt0_ltab.tallLT ka X i u mu.
Definition dueF (t:lin3w48_fast.ent) (i:nat) (u q mu:Z) : bool := cutF1 X t (u+1) mu &&& lin3ya8_z_xt3_lnum.priceT ka X i u q &&& (0<=?u)%Z &&& (u+1<?mu)%Z.
Lemma cut_f i u mu : cutLF (lin3ya0_z_w48_fast.direct ka X i) i u mu=cutLT ka X i u mu.
Proof. unfold cutLF,lin3ya8_z_xt0_ltab.cutLT. rewrite cut_l1. reflexivity. Qed.
Lemma due_f i u q mu : dueF (lin3ya0_z_w48_fast.direct ka X i) i u q mu=stateT ka X true i u q mu.
Proof. unfold dueF,lin3ya8_z_xt3_lnum.stateT. rewrite cut_l1. reflexivity. Qed.
Definition rowsAF (C Q:Z) : bool :=
 lin3xg2_num.chainW M c m hx qx D &&& sizesT ka M c hx D &&& tiesT M c D &&& growT M X m hx qx D C Q &&&
 (let tb:=lin3ya0_z_w48_fast.table ka X (S (S M)) in let g:=lin3ya0_z_w48_fast.getE ka X tb in
  lin3ya0_z_ex6u_fast.tightE (g 0) (8+4*hx+qx) (5+2*hx) X &&& allZ (fun j=>lin3ya0_z_ex6u_fast.tightE (g (S j)) (8+4*hzOf D j+qzOf D j) (5+2*hzOf D j) X) (List.seq 0 (S M)) &&&
  (let p2:=negb (cutLF (g 0) 0 (9+4*hx+qx) m) in
   let es:=List.map (fun j=>if kindZ hx D j then negb (cutLF (g (S j)) (S j) (tz D j) (mz hx D j-1)%Z) else false) (List.seq 0 (S c)) in
   let e:=fun j=>List.nth j es false in
   frontR M hx qx D p2 e &&& (if p2 then dueF (g 0) 0 (9+4*hx+qx) qx m else true) &&&
   allZ (fun j=>if e j then dueF (g (S j)) (S j) (tz D j) (qzOf D j) (mz hx D j-1)%Z else true) (List.seq 0 (S c)))).
Theorem rows_fastA C Q : rowsAF C Q=rowsA ka M c X m hx qx D C Q.
Proof.
 unfold rowsAF,rowsA,rowsR,lin3ya8_z_xt0_ltab.baseLT,numsR. cbv zeta. set (e:=fun j=>List.nth j _ false).
 assert (Ee:forall j,e j=pick ka c X hx D j).
 { intro j. unfold e,pick. destruct (Nat.leb j c) eqn:J.
   - apply Nat.leb_le in J. rewrite (List.nth_indep _ false (if kindZ hx D 0 then negb (cutLF (lin3ya0_z_w48_fast.getE ka X (lin3ya0_z_w48_fast.table ka X (S (S M))) 1) 1 (tz D 0) (mz hx D 0-1)%Z) else false)) by (rewrite List.length_map,List.length_seq;clear - J;lia).
     rewrite (List.map_nth (fun j=>if kindZ hx D j then negb (cutLF (lin3ya0_z_w48_fast.getE ka X (lin3ya0_z_w48_fast.table ka X (S (S M))) (S j)) (S j) (tz D j) (mz hx D j-1)%Z) else false)).
     rewrite List.seq_nth by (clear - J;lia). cbn [Nat.add]. rewrite lin3ya0_z_w48_fast.get_eq,cut_f. reflexivity.
   - apply Nat.leb_gt in J. apply List.nth_overflow. rewrite List.length_map,List.length_seq. clear - J. lia. }
 rewrite !lin3ya0_z_w48_fast.get_eq,!lin3ya0_z_ex6u_fast.tight_l,cut_f,due_f. fold (pick2 ka X m hx qx).
 rewrite (all_l1 (fun j=>lin3ya0_z_ex6u_fast.tightE (lin3ya0_z_w48_fast.getE ka X (lin3ya0_z_w48_fast.table ka X (S (S M))) (S j)) (8+4*hzOf D j+qzOf D j) (5+2*hzOf D j) X)
  (fun j=>lin3ya0_z_w48_c_y01g_fast.tightLZ ka (S j) (8+4*hzOf D j+qzOf D j) (5+2*hzOf D j) X)) by (intro j;rewrite lin3ya0_z_w48_fast.get_eq;apply lin3ya0_z_ex6u_fast.tight_l).
 assert (EF:frontR M hx qx D (pick2 ka X m hx qx) e=frontR M hx qx D (pick2 ka X m hx qx) (pick ka c X hx D)).
 { unfold frontR. rewrite (last_ext (ffR hx D e) (ffR hx D (pick ka c X hx D))) by (intros j fr;unfold ffR;rewrite Ee;reflexivity). reflexivity. }
 rewrite EF.
 rewrite (all_ext (fun j=>if e j then dueF (lin3ya0_z_w48_fast.getE ka X (lin3ya0_z_w48_fast.table ka X (S (S M))) (S j)) (S j) (tz D j) (qzOf D j) (mz hx D j-1)%Z else true)
  (fun j=>if kindZ hx D j then cutOr ka X (pick ka c X hx D j) (S j) (tz D j) (qzOf D j) (mz hx D j-1)%Z else true)).
 - assert (E2:(if pick2 ka X m hx qx then stateT ka X true 0 (9+4*hx+qx) qx m else true)=cutOr ka X (pick2 ka X m hx qx) 0 (9+4*hx+qx) qx m).
   { unfold cutOr. destruct (pick2 ka X m hx qx) eqn:P;[reflexivity|]. unfold pick2 in P. destruct (cutLT ka X 0 (9+4*hx+qx) m);[reflexivity|discriminate P]. }
   rewrite E2. apply Bool.eq_iff_eq_true. rewrite !lazy_and. tauto.
 - intros j J. rewrite Ee,lin3ya0_z_w48_fast.get_eq,due_f. unfold cutOr. destruct (pick ka c X hx D j) eqn:P.
   + unfold pick in P. destruct (Nat.leb j c);[|discriminate P]. destruct (kindZ hx D j);[reflexivity|discriminate P].
   + unfold pick in P. rewrite (proj2 (Nat.leb_le j c)) in P by (clear - J;lia). destruct (kindZ hx D j);[|reflexivity]. destruct (cutLT ka X (S j) (tz D j) (mz hx D j-1)%Z);[reflexivity|discriminate P].
Qed.
End Tests.
Theorem onRow_A N r : onRow rowsAF N r=onRow rowsA N r.
Proof. exact (rows_fastA _ _ _ _ _ _ _ _ _ _). Qed.
Theorem given_fast : lin3ya7_rest.tableGiven (onRow rowsAF).
Proof. intros N r m CR QE K V Lf Li Ro Lt Es Ee H. rewrite onRow_A in H. exact (given_auto N r m CR QE K V Lf Li Ro Lt Es Ee H). Qed.
(* the same with fast products *)
Definition tollQ := ltac:(let b:=eval cbv beta delta [lin3xt0_lnum.W48.tollLT2] in lin3xt0_lnum.W48.tollLT2 in let b:=eval pattern lin3w48_pow.mulU,lin3w48_pow.mulD,lin3w48_c_w11_tests.gD,lin3w48_c_w11_tests.kL in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G lin3xg8_pow.mulUq lin3xg8_pow.mulDq lin3xg8_more.q_w48_c_w11_tests_gD lin3xg8_reg.q_w48_c_w11_tests_kL) in exact r end).
Lemma tollQ_ok k j U I X : tollQ k j U I X=lin3xt0_lnum.W48.tollLT2 k j U I X.
Proof. unfold tollQ,lin3xt0_lnum.W48.tollLT2. rewrite !lin3xg8_pow.mulUq_ok,!lin3xg8_pow.mulDq_ok,lin3xg8_more.q_w48_c_w11_tests_gD_ok,lin3xg8_reg.q_w48_c_w11_tests_kL_ok. reflexivity. Qed.
Definition tallQ (ka:nat) (X:Z) (i:nat) (u mu:Z) : bool := (9<=?u)%Z &&& tollQ ka i u (u/2)%Z X &&& q_w48_c_y01g_fast_zeroLZ ka i mu X.
Lemma tallQ_ok ka X i u mu : tallQ ka X i u mu=lin3ya8_z_xt0_ltab.tallLT ka X i u mu.
Proof. unfold tallQ,lin3ya8_z_xt0_ltab.tallLT. rewrite tollQ_ok,q_w48_c_y01g_fast_zeroLZ_ok. reflexivity. Qed.
Definition lowQ := ltac:(let b:=eval cbv beta delta [lin3ya8_z_xt3_lcap.lowGZ] in lin3ya8_z_xt3_lcap.lowGZ in let b:=eval pattern lin3ya0_z_w48_pow.mulU,lin3ya0_z_w48_c_w11_tests.gU,lin3ya0_z_w48_c_w11_tests.kU,lin3ya0_z_w48_pow.mulD,lin3ya0_z_w48_c_w11_tests.topD in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_w11_tests_gU q_w48_c_w11_tests_kU mulDq q_w48_c_w11_tests_topD) in exact r end).
Lemma lowQ_ok k j U I X : lowQ k j U I X=lin3ya8_z_xt3_lcap.lowGZ k j U I X.
Proof. unfold lowQ,lin3ya8_z_xt3_lcap.lowGZ. rewrite !mulUq_ok,!mulDq_ok,q_w48_c_w11_tests_gU_ok,q_w48_c_w11_tests_kU_ok,q_w48_c_w11_tests_topD_ok. reflexivity. Qed.
Definition priceQ (ka:nat) (X:Z) (i:nat) (u q:Z) : bool :=
 if (q=?1)%Z then q_xf4_cap_underGZ ka i u (u/2) X &&& (if Nat.leb i 1 then true else lowQ ka i u (u/2) X) else if (q=?0)%Z then q_xb7_cap_capGZ 3 ka i u (u/2) X else if (q=?2)%Z then q_xb7_cap_capGZ 3 ka i u (u/2) X else false.
Lemma priceQ_ok ka X i u q : priceQ ka X i u q=lin3ya8_z_xt3_lnum.priceT ka X i u q.
Proof. unfold priceQ,lin3ya8_z_xt3_lnum.priceT,lin3ya8_z_xt3_lnum.evenT,lin3ya8_z_xt3_lnum.oddT,lin3ya8_z_xt3_lnum.lowOK. rewrite q_xf4_cap_underGZ_ok,q_xb7_cap_capGZ_ok,lowQ_ok. reflexivity. Qed.
Definition cutQ (ka:nat) (X:Z) (t:lin3w48_fast.ent) (i:nat) (u mu:Z) : bool := if q_xe5_num_cutF1 X t u mu then true else tallQ ka X i u mu.
Definition dueQ (ka:nat) (X:Z) (t:lin3w48_fast.ent) (i:nat) (u q mu:Z) : bool := q_xe5_num_cutF1 X t (u+1) mu &&& priceQ ka X i u q &&& (0<=?u)%Z &&& (u+1<?mu)%Z.
Lemma cutQ_ok ka X t i u mu : cutQ ka X t i u mu=cutLF ka X t i u mu. Proof. unfold cutQ,cutLF. rewrite q_xe5_num_cutF1_ok,tallQ_ok. reflexivity. Qed.
Lemma dueQ_ok ka X t i u q mu : dueQ ka X t i u q mu=dueF ka X t i u q mu. Proof. unfold dueQ,dueF. rewrite q_xe5_num_cutF1_ok,priceQ_ok. reflexivity. Qed.
Definition rowsAQ := ltac:(let b:=eval cbv beta delta [rowsAF] in rowsAF in let b:=eval pattern lin3ya0_z_w48_fast.table,lin3ya0_z_w48_fast.getE,lin3ya0_z_ex6u_fast.tightE,cutLF,dueF in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_table q_w48_fast_getE q_ex6u_fast_tightE cutQ dueQ) in exact r end).
Theorem rows_quickA ka M c X m hx qx D C Q : rowsAQ ka M c X m hx qx D C Q=rowsAF ka M c X m hx qx D C Q.
Proof.
 unfold rowsAQ,rowsAF. cbv zeta. rewrite !q_w48_fast_table_ok,!q_w48_fast_getE_ok,!q_ex6u_fast_tightE_ok,!cutQ_ok,!dueQ_ok.
 rewrite (List.map_ext (fun j=>if kindZ hx D j then negb (cutQ ka X (q_w48_fast_getE ka X (lin3ya0_z_w48_fast.table ka X (S (S M))) (S j)) (S j) (tz D j) (mz hx D j-1)%Z) else false)
  (fun j=>if kindZ hx D j then negb (cutLF ka X (lin3ya0_z_w48_fast.getE ka X (lin3ya0_z_w48_fast.table ka X (S (S M))) (S j)) (S j) (tz D j) (mz hx D j-1)%Z) else false)) by (intro j;rewrite q_w48_fast_getE_ok,cutQ_ok;reflexivity).
 repeat match goal with |- (if _ then _ else _)=(if _ then _ else _) => apply if_ext end;try reflexivity.
 all:apply allH_ext;intro j;rewrite q_w48_fast_getE_ok,?q_ex6u_fast_tightE_ok,?dueQ_ok;reflexivity.
Qed.
Definition tabAq : nat->LineLevel->bool := onRow rowsAQ.
Theorem tabA_q N r : tabAq N r=onRow rowsA N r.
Proof. unfold tabAq. rewrite <-onRow_A. exact (rows_quickA _ _ _ _ _ _ _ _ _ _). Qed.
End WidthS.
