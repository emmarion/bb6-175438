(* lin3xk4_wide: the row table with the PRICE number (tightLZ) asked of every row from three up, no corner number (rowsK), as a table for the generic level step of lin3xg2_level; its line checker
   priceLine (all stops of lineDates and the merge root, the short merge to 412, CrossFour lean to 60/13, the odd-turn collision stop); priceOver old accepts whatever old accepts or priceLine accepts;
   linePrice = over the union of the three widest line checkers so far (lin3xj2_wide.lineLean, lin3xi3_level.lineC, lin3xh0_line.lineAny).  First argument = INDEX = level - 4. *)
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3y01h_cap lin3ex6u_y01h_free lin3ex6u_base.
From L3 Require lin3h92_meter lin3x07_short lin3x07_site lin3e395_band lin3w48_c_y01g_num lin3w48_c_y01g_fast lin3w48_fast lin3ex6u_fast lin3x32_frame lin3v05_end lin3i22_rear lin3xe5_level lin3xe1_wire lin3xg2_root lin3xg2_wide lin3xg2_kind lin3xh4_wide lin3xj2_wide lin3xi3_level lin3xi3_wake lin3xg3_wide lin3xh0_line lin3xk4_num.
From L3 Require Import lin3xe5_num lin3xf2_num lin3xg2_num lin3xg2_level lin3xg2_branch lin3xg2_dates.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Section Tests.
Variables (ka M c:nat) (X m hx qx:Z) (D:list Z).
Definition numsK : bool :=
 lin3w48_c_y01g_fast.tightLZ ka 0 (8+4*hx+qx) (5+2*hx) X &&& allZ (fun j=>lin3w48_c_y01g_fast.tightLZ ka (S j) (8+4*hzOf D j+qzOf D j) (5+2*hzOf D j) X) (List.seq 0 (S M)) &&&
 cutT1 ka X 0 (9+4*hx+qx) m &&& allZ (fun j=>if kindZ hx D j then cutT1 ka X (S j) (tz D j) (mz hx D j-1)%Z else true) (List.seq 0 (S c)).
Definition numsKF : bool :=
 let tb:=lin3w48_fast.table ka X (S (S M)) in let g:=lin3w48_fast.getE ka X tb in
 lin3ex6u_fast.tightE (g 0%nat) (8+4*hx+qx) (5+2*hx) X &&& allZ (fun j=>lin3ex6u_fast.tightE (g (S j)) (8+4*hzOf D j+qzOf D j) (5+2*hzOf D j) X) (List.seq 0 (S M)) &&&
 cutF1 X (g 0%nat) (9+4*hx+qx) m &&& allZ (fun j=>if kindZ hx D j then cutF1 X (g (S j)) (tz D j) (mz hx D j-1)%Z else true) (List.seq 0 (S c)).
Lemma nums_eqK : numsKF=numsK.
Proof.
 unfold numsKF,numsK. cbv zeta. rewrite !lin3w48_fast.get_eq,!lin3ex6u_fast.tight_l,cut_l1.
 rewrite (all_l1 (fun j=>lin3ex6u_fast.tightE (lin3w48_fast.getE ka X (lin3w48_fast.table ka X (S (S M))) (S j)) (8+4*hzOf D j+qzOf D j) (5+2*hzOf D j) X)
  (fun j=>lin3w48_c_y01g_fast.tightLZ ka (S j) (8+4*hzOf D j+qzOf D j) (5+2*hzOf D j) X)) by (intro j;rewrite lin3w48_fast.get_eq;apply lin3ex6u_fast.tight_l).
 rewrite (all_l1 (fun j=>if kindZ hx D j then cutF1 X (lin3w48_fast.getE ka X (lin3w48_fast.table ka X (S (S M))) (S j)) (tz D j) (mz hx D j-1)%Z else true) (fun j=>if kindZ hx D j then cutT1 ka X (S j) (tz D j) (mz hx D j-1)%Z else true)) by (intro j;rewrite lin3w48_fast.get_eq,cut_l1;reflexivity).
 reflexivity.
Qed.
Definition rowsK (C Q:Z) : bool := chainW M c m hx qx D &&& sizesT ka M c hx D &&& tiesT M c D &&& growT M X m hx qx D C Q &&& frontM M hx qx D &&& numsK.
Definition rowsKF (C Q:Z) : bool := chainW M c m hx qx D &&& sizesT ka M c hx D &&& tiesT M c D &&& growT M X m hx qx D C Q &&& frontM M hx qx D &&& numsKF.
End Tests.
Theorem tableK_sound : tableSound (onRow rowsK).
Proof.
 intros N r m CR QE K V Lf Lim Room Cap Late EC EQ T. unfold onRow,rowsK,numsK in T. rewrite !lazy_and in T.
 destruct T as (((((Ch & Sz) & Ti) & Gr) & Fr) & (((T2 & T3) & C2) & Cu)).
 assert (KM:level N=N-2+6) by (clear - K;unfold level in *;lia). assert (K7:7<=level N) by (clear - K;lia).
 assert (B:lin3xk4_num.baseTight (level N) (N-2) (indexC r) (lin3w48_c_y01g_num.scaleZ (level N)) (lM r) (idx (lU r)) (quo (lU r)) (datesZ (N-2) (lCut r)) (startZ r) (endZ r)=true).
 { unfold lin3xk4_num.baseTight. rewrite !lazy_and. tauto. }
 refine (lin3xk4_num.dates_sound N (N-2) (indexC r) m _ _ _ _ _ _ K7 V (quo_range (lU r)) B K KM Lf Lim Room Cap CR QE Late EC EQ _ Fr).
 intros j J E. pose proof (all_seq _ _ _ Cu j ltac:(clear - J;lia)) as F. cbv beta in F. rewrite E in F. exact F.
Qed.
(* the odd-turn collision stop of lin3xi3_level over any table and any root test *)
Section Coll.
Variables tab root : nat -> LineLevel -> bool.
Hypothesis Tab : tableSound tab.
Hypothesis Root : rootSound root.
Definition collG (N:nat) (r:LineLevel) : bool := match lS r with MergeLift => lin3xi3_level.collT (level N) (lQ r) &&& baseG tab root N (lin3xe1_wire.asPass r) | _ => false end.
Theorem collG_level : levelSound collG.
Proof.
 intros N r src dst0 Start Run En H. unfold collG in H. destruct (lS r);try discriminate H. apply lazy_and in H. destruct H as (B & T).
 destruct (facts_n tab root N (lin3xe1_wire.asPass r) T) as (Tu & K9 & K41). cbn [lin3xe1_wire.asPass lQ] in Tu.
 assert (K7:7<=level N) by exact (Nat.le_trans _ _ _ (le_S _ _ (le_S _ _ (le_n 7))) K9).
 pose proof B as F. unfold lin3xi3_level.collT in F. repeat rewrite lazy_and in F.
 pose proof (lin3w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 (proj1 F)))) as Ga.
 destruct (lin3xi3_level.coll_ok N _ K9 Tu B) as (C1 & C2 & Ev).
 refine (line_pass tab root Tab Root N (lin3xe1_wire.asPass r) src dst0 Start Run En _ _ T ltac:(discriminate) ltac:(discriminate) (lin3xi3_wake.pass_collF N K41 K9 Ga C1 C2 Ev) _).
 split;[apply le_S,le_n|]. clear. lia.
Qed.
End Coll.
Section Branch.
Variable tab : nat -> LineLevel -> bool.
Hypothesis Tab : tableSound tab.
Notation rootT32 := lin3xe5_level.rootT32.
Definition dateG : nat -> LineLevel -> bool := extG lin3xg2_wide.mergeSel (fun r=>r) lin3xg2_wide.mergeB tab (lineG tab rootT32).
Definition stopsG (N:nat) (r:LineLevel) : bool :=
 if dateG N r then true else if lin3xh4_wide.shortG tab rootT32 N r then true else if lin3xj2_wide.fourLeanG tab rootT32 N r then true else collG tab rootT32 N r.
Theorem stopsG_level : levelSound stopsG.
Proof.
 intros N r src dst0 Start Run En H. unfold stopsG in H.
 destruct (dateG N r) eqn:E1.
 { exact (ext_level _ _ _ _ _ lin3xg2_wide.merge_sound Tab (fun N r src dst0=>lineG_level _ _ Tab lin3xg2_root.root32_sound N r src dst0) N r src dst0 Start Run En E1). }
 destruct (lin3xh4_wide.shortG tab rootT32 N r) eqn:E2;[exact (lin3xh4_wide.shortG_level _ _ Tab lin3xg2_root.root32_sound N r src dst0 Start Run En E2)|].
 destruct (lin3xj2_wide.fourLeanG tab rootT32 N r) eqn:E3;[exact (lin3xj2_wide.fourLeanG_level _ _ Tab lin3xg2_root.root32_sound N r src dst0 Start Run En E3)|].
 exact (collG_level _ _ Tab lin3xg2_root.root32_sound N r src dst0 Start Run En H).
Qed.
End Branch.
Definition priceLine : nat -> LineLevel -> bool := stopsG (onRow rowsK).
Definition priceLineF : nat -> LineLevel -> bool := stopsG (onRow rowsKF).
Lemma onRow_K N r : onRow rowsKF N r=onRow rowsK N r.
Proof. unfold onRow,rowsKF,rowsK. rewrite nums_eqK. reflexivity. Qed.
Theorem priceLine_eq N r : priceLineF N r=priceLine N r.
Proof.
 unfold priceLineF,priceLine,stopsG,dateG,extG,lin3xh4_wide.shortG,lin3xj2_wide.fourLeanG,collG,baseG. rewrite (lineG_ext _ _ lin3xe5_level.rootT32 onRow_K),!onRow_K. reflexivity.
Qed.
Theorem priceLine_level : levelSound priceLine.
Proof. exact (stopsG_level _ tableK_sound). Qed.
Definition priceOver (old:nat->LineLevel->bool) (N:nat) (r:LineLevel) : bool := if priceLine N r then true else old N r.
Theorem priceOver_level old : levelSound old -> levelSound (priceOver old).
Proof.
 intros Old N r src dst0 Start Run En H. unfold priceOver in H. destruct (priceLine N r) eqn:E;[exact (priceLine_level N r src dst0 Start Run En E)|].
 exact (Old N r src dst0 Start Run En H).
Qed.
Theorem priceOver_keep old N r : old N r=true -> priceOver old N r=true.
Proof. intro H. unfold priceOver. destruct (priceLine N r);[reflexivity|exact H]. Qed.
Theorem priceOver_new old N r : priceLine N r=true -> priceOver old N r=true.
Proof. intro H. unfold priceOver. rewrite H. reflexivity. Qed.
(* the union of the widest line checkers before this one *)
Definition lineOld (N:nat) (r:LineLevel) : bool := if lin3xj2_wide.lineLean N r then true else if lin3xi3_level.lineC N r then true else lin3xh0_line.lineAny N r.
Theorem lineOld_level : levelSound lineOld.
Proof.
 intros N r src dst0 Start Run En H. unfold lineOld in H. destruct (lin3xj2_wide.lineLean N r) eqn:E1;[exact (lin3xj2_wide.lineLean_level N r src dst0 Start Run En E1)|].
 destruct (lin3xi3_level.lineC N r) eqn:E2;[exact (lin3xi3_level.lineC_level N r src dst0 Start Run En E2)|].
 exact (lin3xh0_line.all_levelL2 N (lin3xh0_line.Line r) src dst0 Start Run En H).
Qed.
Definition linePrice : nat -> LineLevel -> bool := priceOver lineOld.
Theorem linePrice_level : levelSound linePrice.
Proof. exact (priceOver_level _ lineOld_level). Qed.
Theorem linePrice_lean N r : lin3xj2_wide.lineLean N r=true -> linePrice N r=true.
Proof. intro H. apply priceOver_keep. unfold lineOld. rewrite H. reflexivity. Qed.
Theorem linePrice_coll N r : lin3xi3_level.lineC N r=true -> linePrice N r=true.
Proof. intro H. apply priceOver_keep. unfold lineOld. rewrite H. destruct (lin3xj2_wide.lineLean N r);reflexivity. Qed.
Theorem linePrice_any N r : lin3xh0_line.allL2 N (lin3xh0_line.Line r)=true -> linePrice N r=true.
Proof. intro H. cbn [lin3xh0_line.allL2] in H. apply priceOver_keep. unfold lineOld. rewrite H. destruct (lin3xj2_wide.lineLean N r),(lin3xi3_level.lineC N r);reflexivity. Qed.
