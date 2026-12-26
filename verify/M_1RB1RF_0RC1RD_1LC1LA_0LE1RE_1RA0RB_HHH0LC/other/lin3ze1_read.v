(* lin3ze1_read, by hand (stage lin3ze1): A TIED ROW THAT PAYS (date m = deadline) AFTER ONE MORE VISIT (deadline S m), READ FROM F1 AS FROM FE.
   tied_read   : any row (d,r) of a size PL k (S i) with multiplier lamT i; marker 0 saved or gone at m; entry fr <> FV; THE SAME RUNS AND THE SAME EXIT frontOf s for FE and F1 (s the slot of the date).
   tied_visit  : any row (d,r): the visit; no front enters it.
   tie_reads_any, tie_reads_F1 : the row j >= 2 of level k, premises of lin3xz2_row.TieReads;   tie_exit : frontOf is not the exit of the row before that visit on F1 (backF1) at slots 0, 1, 2,
     so the form lin3ya6_lcover.RW k j true F1, whose exit is that of the unraised row, is the wrong statement there.
   tieNx s b f : the exit as a function (b = deadline raised?, f = entry front);   tied_plain, tied_rows : any row (d,r), plain deadline, and both deadlines in one statement;   tie_rows : the same for the row j of level k;
     tie_over_short : the tied row above a one-short carry row at its plain deadline;
     tie_hands / tie_plain_F1 : the front handed up, by date mod 4.
   No level, no level cap, no bound on the date but 13 <= m, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xs6_z_w12_guards lin3xs6_z_w03_size lin3xs6_z_w12_guards lin3w01_ties lin3w01_tiesb lin3xz1_walk lin3ya6_lcover lin3xz2_tie lin3xz2_row lin3xy4_raise lin3xy0_row lin3xu0_row lin3xu0_state lin3xv6_link lin3ya2_lean lin3ya8_z_xt0_tall lin3ya8_z_xv4_state lin3e663_drift lin3i17_zone lin3w12_rowg lin3w12_guards lin3w48_c_w12_level lin3i12_fee lin3e40_w4 lin3f59_rows lin3h78_wide lin3w11_rows
  lin3e647_price lin3e729_row lin3e771_retry lin3f34_rows lin3e766_view lin3e672_lean lin3h97_row lin3exv_edge lin3e716_turn lin3e725_tag lin3f56_lean lin3e729_caller lin3e565_seed lin3e318_three lin3e695_turn.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e573_order lin3e659_bound lin3e227_upper lin3e570_row lin3e714_train lin3f27_link lin3f27_fold lin3xs6_z_f10_guard lin3xv4_link lin3ya8_z_xv4_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation AP := lin3e9_unit.AP.
Local Notation returnFields := lin3e729_caller.returnFields.
Local Notation frontOf := lin3w12_rowg.frontOf.
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Opaque tollL AP valueAt wideMarker rowPrice lin3e671_law.rootDate returnFields.
Theorem tied_read k i d r m j s mg fr lo hi : let P:=dP d in
 7<=k -> i<=k -> dlam d=lin3e39_inst.lamT i -> P=lin3e38_lvl.PL k (S i) -> lin3f59_rows.basicRow (d,r,m,S m,returnFields d r m) -> lin3e318_three.rapid d -> lin3e695_turn.markedFrom d r m ->
 (lin3f56_lean.clearOK d r m /\ paidOK d r m /\ midOK d r m /\ leanOK d r m) -> 13<=m -> (tollL P<=rowPrice d r m)%Z -> (valueAt d r m 0<=AP P)%Z \/ lin3exv_edge.spentMark d r m ->
 s<=3 -> m=lin3e565_seed.thirdDate j+s -> fr<>FV -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r m (S m)+4<=limit P ->
 walkB mg P (fr,3) (frontOf s,3) lo hi (rowGrow d r m (S m)) 1 (rowRuns d r m (S m) (returnFields d r m)).
Proof.
 intros P K I El Ep B Ra Mk Ln M13 Tl Rs Sl Es Nf R0 R1 Lo Hi. unfold P in *. clear P. destruct Rs as [Sv|Sp].
 - pose proof (lin3ya8_z_xt0_tall.tall_link_lean k i mg d r m (S m) fr j s K I El Ep B Ra Mk Ln ltac:(lia) Tl ltac:(replace (S m-1) with m by lia;exact Sv) Sl Es R0 R1) as L.
   pose proof (lin3ya8_z_xv4_state.link_walk mg (d,r,m,S m,returnFields d r m) _ _ lo hi L) as W. cbv zeta in W. cbn [rowsGrow rowsRuns] in W. rewrite Nat.add_0_r in W. exact (W Lo Hi).
 - pose proof B as (_ & Rg & Pl & _ & Lu & _). destruct Ln as (Cl & HA & HB & HC). pose proof (proj1 Rg) as Rs. pose proof (proj1 Rs) as Big.
   pose proof (lin3h78_wide.toll_form _ Rs) as Tf. pose proof (lin3h78_wide.ap_form _ Rs) as Af. pose proof (lin3w11_rows.size_pow _ Big) as S0.
   assert (Ta:(AP (dP d)<tollL (dP d))%Z) by lia. assert (T0:(0<=tollL (dP d))%Z) by lia.
   destruct (lin3w12_rowg.slot_any d r j s m Rg (proj1 (proj2 Pl)) ltac:(rewrite El;apply lin3e40_w4.lamT_ge) Sl Es (fun a0 A=>lin3i12_fee.basic_early _ _ _ _ _ a0 B A)) as (Bk & Bf).
   destruct (lin3e663_drift.reached_bar d r m (m/2) (le_n _) (Z.lt_le_trans _ _ _ Ta Tl)) as (Fo & _).
   rewrite <-Bf. refine (lin3xz2_tie.tied_gone d r m _ mg fr lo hi R0 R1 Big Pl _ Cl _ (lin3i17_zone.cut_gaps d r m _ _ B ltac:(lia)) _ T0 Sp Bk Nf Lo Hi).
   + split;[clear -Big;lia|exact (conj Lu (conj HA (conj HB HC)))].
   + exact (lin3e716_turn.digits_from d r i m (proj1 Pl) El Mk Fo m (le_n _)).
   + apply (Nat.div_le_lower_bound m 2 2);lia.
Qed.
(* THE EXIT OF A TIED ROW as a function of (deadline raised?, entry front), s the slot of its date: the shape of lin3xz1_state's nx : bool -> front -> front *)
Definition tieNx (s:nat) (b:bool) (f:front) : front := if b then frontOf s else if lin3w48_c_w12_level.isF1 f then lin3w12_guards.backF1 s else frontOf s.
(* the row at its plain deadline, any (d,r): the free row of lin3xs6_z_w03_size / _w12_guards *)
Theorem tied_plain i d r m j s mg fr lo hi : dlam d=lin3e39_inst.lamT i -> lin3f59_rows.basicRow (d,r,m,m,returnFields d r m) -> 13<=m -> s<=3 -> m=lin3e565_seed.thirdDate j+s -> rOK mg -> rOK (mg+1) ->
 Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo -> hi+rowGrow d r m m+4<=limit (dP d) ->
 walkB mg (dP d) (fr,3) (tieNx s false fr,3) lo hi (rowGrow d r m m) 1 (rowRuns d r m m (returnFields d r m)).
Proof.
 intros El B M13 Sl Es R0 R1 Lo Hi. pose proof B as (_ & R & Pl & _). pose proof (proj1 (proj1 R)) as Big. assert (Lm:(2<=dlam d)%Z) by (rewrite El;apply lin3e40_w4.lamT_ge).
 destruct (lin3w12_rowg.slot_any d r j s m R (proj1 (proj2 Pl)) Lm Sl Es (fun a A=>lin3i12_fee.basic_early _ _ _ _ _ a B A)) as (Bg & Fb).
 assert (F:lin3xs6_z_w12_guards.freeAt mg (d,r,m,m,returnFields d r m) (fr,3) (tieNx s false fr,3)).
 { unfold tieNx. destruct fr;cbn [lin3w48_c_w12_level.isF1].
   - refine (lin3xs6_z_w03_size.tie_gen mg d r m m _ (FE,3) (FE,3) (frontOf s,3) R0 R1 ltac:(lia) B ltac:(lia) _ _ _ Bg Fb);[exact (lin3w01_tiesb.gok_other FE (m/2) ltac:(discriminate))|exact (lin3w01_tiesb.gaps_other FE (m/2) ltac:(discriminate))].
   - apply (lin3xs6_z_w12_guards.tie_gen2 mg d r m m _ (F1,3) (F1,3) _ _ R0 R1 ltac:(lia) B ltac:(lia) (lin3w01_ties.gok_f1 _) (lin3w01_ties.gaps_f1 _));
     exact (proj1 (lin3xu0_state.tie_slot_F1 d r m j s R (proj1 (proj2 Pl)) Lm Sl Es B)) || exact (proj2 (lin3xu0_state.tie_slot_F1 d r m j s R (proj1 (proj2 Pl)) Lm Sl Es B)).
   - refine (lin3xs6_z_w03_size.tie_gen mg d r m m _ (FV,3) (FE,3) (frontOf s,3) R0 R1 ltac:(lia) B ltac:(lia) _ _ _ Bg Fb);[exact (lin3w01_ties.gok_fv (m/2))|exact (lin3w01_ties.gaps_fv (m/2) (lin3w01_ties.half_pos m ltac:(lia)))]. }
 pose proof (lin3ya8_z_xv4_state.link_walk mg (d,r,m,m,returnFields d r m) (fr,3) (tieNx s false fr,3) lo hi (lin3ya8_z_xt0_tall.free_link _ _ _ _ F)) as W. cbv zeta in W. cbn [rowsGrow rowsRuns] in W. rewrite Nat.add_0_r in W. exact (W Lo Hi).
Qed.
(* BOTH DEADLINES, any (d,r): b = the deadline is raised by one *)
Theorem tied_rows k i d r m j s (b:bool) mg fr lo hi : let m':=if b then S m else m in
 7<=k -> i<=k -> dlam d=lin3e39_inst.lamT i -> dP d=lin3e38_lvl.PL k (S i) -> lin3f59_rows.basicRow (d,r,m,m,returnFields d r m) -> 13<=m -> s<=3 -> m=lin3e565_seed.thirdDate j+s -> rOK mg -> rOK (mg+1) ->
 (b=true -> lin3e318_three.rapid d /\ lin3e695_turn.markedFrom d r m /\ (lin3f56_lean.clearOK d r m /\ paidOK d r m /\ midOK d r m /\ leanOK d r m) /\ (tollL (dP d)<=rowPrice d r m)%Z /\
   ((valueAt d r m 0<=AP (dP d))%Z \/ lin3exv_edge.spentMark d r m) /\ fr<>FV) ->
 Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo -> hi+rowGrow d r m m'+4<=limit (dP d) ->
 walkB mg (dP d) (fr,3) (tieNx s b fr,3) lo hi (rowGrow d r m m') 1 (rowRuns d r m m' (returnFields d r m)).
Proof.
 intros m' K I El Ep B M13 Sl Es R0 R1 H Lo Hi. unfold m' in *. clear m'. destruct b;[|exact (tied_plain i d r m j s mg fr lo hi El B M13 Sl Es R0 R1 Lo Hi)].
 destruct (H eq_refl) as (Ra & Mk & Ln & Tl & Rs & Nf). exact (tied_read k i d r m j s mg fr lo hi K I El Ep B Ra Mk Ln M13 Tl Rs Sl Es Nf R0 R1 Lo Hi).
Qed.
Theorem tied_visit d r i m (T:list lin3b2_rle.run) : lin3e647_price.priceStop d r m m -> lin3e729_row.readyRow d r i m (S m) -> (tollL (dP d)<=rowPrice d r m)%Z ->
 lin3e672_lean.walks (dP d) (rowIn d r m) [] (rowRuns d r m m (returnFields d r m) T) [] (rowRuns d r m (S m) (returnFields d r m) T).
Proof.
 intros Ps Rd Tl. destruct (Rd ltac:(lia)) as (_ & _ & Rap & _).
 pose proof (lin3e771_retry.retry_more d r i m m T (lin3e771_retry.extend_stop d r m m Rap Ps Tl) Rd (le_n _) Tl) as W.
 rewrite (lin3f34_rows.retry_one d r m m T (or_intror Tl)),(lin3f34_rows.retry_one d r m (S m) T (or_intror Tl)) in W. exact W.
Qed.
Theorem tie_reads_any k j fr lo hi : 7<=k -> j+4<=k -> 2<=j -> rU k j=rM k j -> 13<=rU k j -> (tollL (dP (rD k j))<=rowPrice (rD k j) (rR k j) (rU k j))%Z -> lin3xu0_state.raisedOK k j -> fr<>FV ->
 Z.to_nat (10+Z.of_nat j-536870912)+(Pnx (dP (rD k j))+39)<=lo -> hi+rowsGrow [lin3xu0_state.rowV k j true lin3xu0_state.Tie]+4<=limit (dP (rD k j)) ->
 walkB (10+Z.of_nat j)%Z (dP (rD k j)) (fr,3) (frontOf (slotOf (Z.of_nat (rU k j))),3) lo hi (rowsGrow [lin3xu0_state.rowV k j true lin3xu0_state.Tie]) 1 (rowsRuns [lin3xu0_state.rowV k j true lin3xu0_state.Tie]).
Proof.
 intros K J J2 Te U13 Pu Rs Nf Lo Hi. assert (Tl:(tollL (dP (rD k j))<=rowPrice (rD k j) (rR k j) (rM k j))%Z) by (rewrite <-Te;exact Pu).
 destruct (lin3xz2_row.tie_ready k j K J J2 Te Tl ltac:(lia)) as (_ & _ & Rp & _ & _ & Mk). destruct (lin3xv6_link.slot_here k j ltac:(lia)) as (Sl & Es). destruct (lin3xv6_link.rok j) as (R0 & R1).
 unfold lin3xu0_state.rowV,lin3xu0_state.lim in Hi|-*. cbv zeta in Hi|-*. cbn [rowsGrow rowsRuns] in Hi|-*. rewrite Nat.add_0_r in Hi|-*. unfold lin3xu0_state.raisedOK in Rs. cbv zeta in Rs. rewrite <-Te in Rs,Hi|-*.
 exact (tied_read k (S j) _ _ _ _ _ _ fr lo hi K ltac:(lia) (lin3xu0_row.row_lam k j K J) (lin3xu0_row.row_size k j K J) (conj eq_refl (proj2 (lin3xu0_row.row_basic k j K J))) Rp Mk
  (lin3ya2_lean.row_lean k j (rU k j) K J ltac:(lia) (le_n _)) U13 Pu Rs Sl Es Nf R0 R1 Lo Hi).
Qed.
Definition TieReadsF1 : Prop := forall k j lo hi, 7<=k -> j+4<=k -> 2<=j -> rU k j=rM k j -> 13<=rU k j -> (tollL (dP (rD k j))<=rowPrice (rD k j) (rR k j) (rU k j))%Z -> lin3xu0_state.raisedOK k j ->
 Z.to_nat (10+Z.of_nat j-536870912)+(Pnx (dP (rD k j))+39)<=lo -> hi+rowsGrow [lin3xu0_state.rowV k j true lin3xu0_state.Tie]+4<=limit (dP (rD k j)) ->
 walkB (10+Z.of_nat j)%Z (dP (rD k j)) (F1,3) (frontOf (slotOf (Z.of_nat (rU k j))),3) lo hi (rowsGrow [lin3xu0_state.rowV k j true lin3xu0_state.Tie]) 1 (rowsRuns [lin3xu0_state.rowV k j true lin3xu0_state.Tie]).
Theorem tie_reads_F1 : TieReadsF1.
Proof. intros k j lo hi K J J2 Te U13 Pu Rs Lo Hi. exact (tie_reads_any k j F1 lo hi K J J2 Te U13 Pu Rs ltac:(discriminate) Lo Hi). Qed.
(* the exits on F1: after the extra visit frontOf, before it (lin3xu0_state.nextS on Tie) backF1; equal only at slot 3 *)
Theorem tie_exit s : s<=3 -> (frontOf s=lin3w12_guards.backF1 s <-> s=3).
Proof. intro H. destruct s as [|[|[|[|s]]]];[split;discriminate|split;discriminate|split;discriminate|split;reflexivity|lia]. Qed.
Theorem tie_rows k j b fr lo hi : 7<=k -> j+4<=k -> 2<=j -> rU k j=rM k j -> 13<=rU k j -> lin3ya6_lcover.GoodE k j ->
 (b=true -> (tollL (dP (rD k j))<=rowPrice (rD k j) (rR k j) (rU k j))%Z /\ lin3xu0_state.raisedOK k j /\ fr<>FV) ->
 Z.to_nat (10+Z.of_nat j-536870912)+(Pnx (dP (rD k j))+39)<=lo -> hi+rowsGrow [lin3xu0_state.rowV k j b lin3xu0_state.Tie]+4<=limit (dP (rD k j)) ->
 walkB (10+Z.of_nat j)%Z (dP (rD k j)) (fr,3) (tieNx (slotOf (Z.of_nat (rU k j))) b fr,3) lo hi (rowsGrow [lin3xu0_state.rowV k j b lin3xu0_state.Tie]) 1 (rowsRuns [lin3xu0_state.rowV k j b lin3xu0_state.Tie]).
Proof.
 intros K J J2 Te U13 G H Lo Hi. destruct b.
 - destruct (H eq_refl) as (Pu & Rs & Nf). exact (tie_reads_any k j fr lo hi K J J2 Te U13 Pu Rs Nf Lo Hi).
 - pose proof (lin3ya6_lcover.rw_plain k j fr K J G lo hi) as W. rewrite (lin3ya6_lcover.tie_reg k j Te) in W. exact (W Lo Hi).
Qed.
(* THE COVER'S CASE: the row j is a one-short carry row at its plain deadline (it exits edgeF FE F1 fr, lin3xz6_carry.carry_walk), its visit has raised the tied row S j: the front handed to row S (S j) *)
Theorem tie_over_short k j fr lo hi : let s:=slotOf (Z.of_nat (rU k (S j))) in 7<=k -> S j+4<=k -> 2<=S j -> rU k (S j)=rM k (S j) -> 13<=rU k (S j) ->
 (tollL (dP (rD k (S j)))<=rowPrice (rD k (S j)) (rR k (S j)) (rU k (S j)))%Z -> lin3xu0_state.raisedOK k (S j) ->
 Z.to_nat (10+Z.of_nat (S j)-536870912)+(Pnx (dP (rD k (S j)))+39)<=lo -> hi+rowsGrow [lin3xu0_state.rowV k (S j) true lin3xu0_state.Tie]+4<=limit (dP (rD k (S j))) ->
 walkB (10+Z.of_nat (S j))%Z (dP (rD k (S j))) (lin3xz1_walk.edgeF FE F1 fr,3) (tieNx s true F1,3) lo hi (rowsGrow [lin3xu0_state.rowV k (S j) true lin3xu0_state.Tie]) 1 (rowsRuns [lin3xu0_state.rowV k (S j) true lin3xu0_state.Tie]).
Proof. intros s K J J2 Te U13 Pu Rs Lo Hi. assert (N:lin3xz1_walk.edgeF FE F1 fr<>FV) by (destruct fr;cbn;discriminate). exact (tie_reads_any k (S j) _ lo hi K J J2 Te U13 Pu Rs N Lo Hi). Qed.
(* the front handed up, by date mod 4: 1 -> FE, 2 -> FV, 3 and 0 -> F1; whatever front the tied row was entered on *)
Theorem tie_hands u f : 9<=u -> tieNx (slotOf (Z.of_nat u)) true f=match u mod 4 with 1=>FE | 2=>FV | _=>F1 end.
Proof.
 intro U. unfold tieNx,lin3w48_c_w12_level.slotOf. pose proof (Nat.div_mod_eq u 4) as D. pose proof (Nat.mod_upper_bound u 4 ltac:(lia)) as M.
 replace ((Z.of_nat u-9) mod 4)%Z with ((Z.of_nat (u mod 4)+3) mod 4)%Z.
 - destruct (u mod 4) as [|[|[|[|a]]]];try reflexivity. exfalso;lia.
 - replace (Z.of_nat u-9)%Z with (Z.of_nat (u mod 4)+3+(Z.of_nat (u/4)-3)*4)%Z by lia. symmetry. apply Z.mod_add. lia.
Qed.
Theorem tie_plain_F1 u : 9<=u -> tieNx (slotOf (Z.of_nat u)) false F1=match u mod 4 with 2=>FE | 3=>FV | _=>F1 end.
Proof.
 intro U. unfold tieNx,lin3w48_c_w12_level.slotOf. pose proof (Nat.div_mod_eq u 4) as D. pose proof (Nat.mod_upper_bound u 4 ltac:(lia)) as M.
 replace ((Z.of_nat u-9) mod 4)%Z with ((Z.of_nat (u mod 4)+3) mod 4)%Z.
 - destruct (u mod 4) as [|[|[|[|a]]]];try reflexivity. exfalso;lia.
 - replace (Z.of_nat u-9)%Z with (Z.of_nat (u mod 4)+3+(Z.of_nat (u/4)-3)*4)%Z by lia. symmetry. apply Z.mod_add. lia.
Qed.
