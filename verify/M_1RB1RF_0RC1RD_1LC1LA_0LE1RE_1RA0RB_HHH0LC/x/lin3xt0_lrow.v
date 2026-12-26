(* lin3xt0_lrow (stage lin3xt0): the line's row table rowsL (price number of every row; a cut row, row two included, by the old test or the tall one), its fast form rowsLF, tableLinked of it, and
   THE ROWS PART: rest_tall N r : restL N r=true -> LineRest N (lin3xs4_line), root any that lin3xg2_root takes except the lean one.  No stop is read here. *)
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3y01h_cap lin3ex6u_y01h_free lin3ex6u_base.
From L3 Require lin3h92_meter lin3x07_short lin3x07_site lin3e395_band lin3w48_c_y01g_num lin3w48_c_y01g_fast lin3w48_fast lin3ex6u_fast lin3x32_frame lin3v05_end lin3i22_rear lin3xe5_level lin3xe1_wire lin3xg2_root lin3xg2_wide lin3xg2_kind lin3xh4_wide lin3xj2_wide lin3xi3_level lin3xi3_wake lin3xg3_wide lin3xh0_line lin3xk4_num.
From L3 Require Import lin3xe5_num lin3xf2_num lin3xg2_num lin3xg2_level lin3xg2_branch lin3xg2_dates.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Unset Lia Cache.

From L3 Require lin3xt0_ltab lin3xt0_lrest lin3xt0_lnum lin3xs4_line.
Section Tests.
Variables (ka M c:nat) (X m hx qx:Z) (D:list Z).
Notation cutLT := lin3xt0_ltab.cutLT.
Definition numsL : bool :=
 lin3w48_c_y01g_fast.tightLZ ka 0 (8+4*hx+qx) (5+2*hx) X &&& allZ (fun j=>lin3w48_c_y01g_fast.tightLZ ka (S j) (8+4*hzOf D j+qzOf D j) (5+2*hzOf D j) X) (List.seq 0 (S M)) &&&
 cutLT ka X 0 (9+4*hx+qx) m &&& allZ (fun j=>if kindZ hx D j then cutLT ka X (S j) (tz D j) (mz hx D j-1)%Z else true) (List.seq 0 (S c)).
Definition tallLE (e:lin3w48_fast.ent) (u mu:Z) : bool := (9<=?u)%Z &&& lin3xt0_lnum.W48.tollLE e u (u/2)%Z X &&& lin3ex6u_fast.zeroLE e mu X.
Definition cutLE (e:lin3w48_fast.ent) (u mu:Z) : bool := if cutF1 X e u mu then true else tallLE e u mu.
Lemma cut_le i u mu : cutLE (lin3w48_fast.direct ka X i) u mu=cutLT ka X i u mu.
Proof. unfold cutLE,lin3xt0_ltab.cutLT,tallLE,lin3xt0_ltab.tallLT. rewrite cut_l1,lin3xt0_lnum.W48.toll_le,lin3ex6u_fast.zero_l. reflexivity. Qed.
Definition numsLF : bool :=
 let tb:=lin3w48_fast.table ka X (S (S M)) in let g:=lin3w48_fast.getE ka X tb in
 lin3ex6u_fast.tightE (g 0%nat) (8+4*hx+qx) (5+2*hx) X &&& allZ (fun j=>lin3ex6u_fast.tightE (g (S j)) (8+4*hzOf D j+qzOf D j) (5+2*hzOf D j) X) (List.seq 0 (S M)) &&&
 cutLE (g 0%nat) (9+4*hx+qx) m &&& allZ (fun j=>if kindZ hx D j then cutLE (g (S j)) (tz D j) (mz hx D j-1)%Z else true) (List.seq 0 (S c)).
Lemma nums_eqL : numsLF=numsL.
Proof.
 unfold numsLF,numsL. cbv zeta. rewrite !lin3w48_fast.get_eq,!lin3ex6u_fast.tight_l,cut_le.
 rewrite (all_l1 (fun j=>lin3ex6u_fast.tightE (lin3w48_fast.getE ka X (lin3w48_fast.table ka X (S (S M))) (S j)) (8+4*hzOf D j+qzOf D j) (5+2*hzOf D j) X)
  (fun j=>lin3w48_c_y01g_fast.tightLZ ka (S j) (8+4*hzOf D j+qzOf D j) (5+2*hzOf D j) X)) by (intro j;rewrite lin3w48_fast.get_eq;apply lin3ex6u_fast.tight_l).
 rewrite (all_l1 (fun j=>if kindZ hx D j then cutLE (lin3w48_fast.getE ka X (lin3w48_fast.table ka X (S (S M))) (S j)) (tz D j) (mz hx D j-1)%Z else true) (fun j=>if kindZ hx D j then cutLT ka X (S j) (tz D j) (mz hx D j-1)%Z else true)) by (intro j;rewrite lin3w48_fast.get_eq,cut_le;reflexivity).
 reflexivity.
Qed.
Definition rowsL (C Q:Z) : bool := chainW M c m hx qx D &&& sizesT ka M c hx D &&& tiesT M c D &&& growT M X m hx qx D C Q &&& frontM M hx qx D &&& numsL.
Definition rowsLF (C Q:Z) : bool := chainW M c m hx qx D &&& sizesT ka M c hx D &&& tiesT M c D &&& growT M X m hx qx D C Q &&& frontM M hx qx D &&& numsLF.
End Tests.
Theorem tableL_linked : lin3xt0_lrest.tableLinked (onRow rowsL).
Proof.
 intros N r m CR QE K V Lf Lim Room Cap Late EC EQ T. unfold onRow,rowsL,numsL in T. rewrite !lazy_and in T.
 destruct T as (((((Ch & Sz) & Ti) & Gr) & Fr) & (((T2 & T3) & C2) & Cu)).
 assert (KM:level N=N-2+6) by (clear - K;unfold level in *;lia). assert (K7:7<=level N) by (clear - K;lia).
 assert (B:lin3xt0_ltab.baseLT (level N) (N-2) (indexC r) (lin3w48_c_y01g_num.scaleZ (level N)) (lM r) (idx (lU r)) (quo (lU r)) (datesZ (N-2) (lCut r)) (startZ r) (endZ r)=true).
 { unfold lin3xt0_ltab.baseLT. rewrite !lazy_and. tauto. }
 refine (lin3xt0_ltab.dates_linked N (N-2) (indexC r) m _ _ _ _ _ _ K7 V (quo_range (lU r)) B K KM Lf Lim Room Cap CR QE Late EC EQ C2 _ Fr).
 intros j J E. pose proof (all_seq _ _ _ Cu j ltac:(clear - J;lia)) as F. cbv beta in F. rewrite E in F. exact F.
Qed.
Lemma onRow_L N r : onRow rowsLF N r=onRow rowsL N r.
Proof. unfold onRow,rowsLF,rowsL. rewrite nums_eqL. reflexivity. Qed.
(* THE PART: root and rows of a line level, tall rows allowed at any index *)
Definition restL (N:nat) (r:LineLevel) : bool := lin3xt0_lrest.notLean r &&& baseG (onRow rowsL) lin3xe5_level.rootT32 N (lin3xe1_wire.asPass r).
Definition restLF (N:nat) (r:LineLevel) : bool := lin3xt0_lrest.notLean r &&& baseG (onRow rowsLF) lin3xe5_level.rootT32 N (lin3xe1_wire.asPass r).
Theorem restL_eq N r : restLF N r=restL N r.
Proof. unfold restLF,restL,baseG. rewrite onRow_L. reflexivity. Qed.
Theorem rest_tall N r : restL N r=true -> lin3xs4_line.LineRest N /\ lin3xs4_line.factsOf N r.
Proof.
 intro H. unfold restL in H. apply lazy_and in H. destruct H as (A & B).
 exact (lin3xt0_lrest.rest_links _ _ tableL_linked lin3xg2_root.root32_sound N r B A).
Qed.
(* whatever the price table of lin3xk4_wide accepts, this one accepts *)
Theorem restL_keep N r : lin3xt0_lrest.notLean r=true -> baseG (onRow lin3xk4_wide.rowsK) lin3xe5_level.rootT32 N (lin3xe1_wire.asPass r)=true -> restL N r=true.
Proof.
 intros A B. unfold restL. rewrite lazy_and. split;[exact A|]. unfold baseG in B |- *. rewrite lazy_and in B |- *. destruct B as (B & R). split;[exact B|]. revert R.
 unfold onRow,lin3xk4_wide.rowsK,rowsL,lin3xk4_wide.numsK,numsL. rewrite !lazy_and. intros (Z0 & ((P & C2) & Cu)). split;[exact Z0|]. split;[split;[exact P|]|].
 - unfold lin3xt0_ltab.cutLT. rewrite C2. reflexivity.
 - revert Cu. apply all_keep. intros j H. destruct (kindZ _ _ j);[|reflexivity]. unfold lin3xt0_ltab.cutLT. rewrite H. reflexivity.
Qed.
