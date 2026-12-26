(* lin3ya8_z_xv4_state: lin3xv4_state over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya6/gen8c.py (generator of lin3ya8): only the items that depend on them and that the base lacks; the rest is imported. *)
From L3 Require lin3e111_marg lin3e573_order lin3e714_train lin3e729_caller lin3e93_sweep lin3i03_meter.
From L3 Require lin3e584_plan lin3e584_row lin3e653_find lin3e671_law lin3e668_law lin3f27_fold lin3f27_link lin3xs6_z_w12_guards lin3w12_rowg lin3xe2_num lin3ya8_z_xt0_tall lin3w48_c_w24_two lin3e668_law.
From Coq Require Import Arith List ZArith NArith Lia Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e83_law lin3e223_place lin3b2_rle lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e227_upper lin3e659_bound lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3e41_fin lin3e653_start lin3e565_tail lin3e566_law lin3e570_row.
From L3 Require Import lin3w11_rows lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3w48_c_w12_level lin3xs6_z_w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast lin3xe2_rows lin3xs6_z_xe2_rows.
Import ListNotations.
From L3 Require lin3f27_fold lin3xs6_z_w12_guards.
From L3 Require Import lin3w48_pow lin3ya0_z_w48_pow lin3w11_mass.
From L3 Require lin3xu0_row.
From L3 Require lin3ya8_z_xv4_link lin3xs6_z_xb7_link lin3ya0_width lin3ya0_z_w48_fast.
From L3 Require Import lin3xu0_state lin3ya8_z_xu0_state lin3xv4_num.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xv4_state.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker horizonX horizonY lin3e93_sweep.p4 lin3e111_marg.BQ rowPrice tollL rowFund lin3e729_caller.returnFields lin3e653_find.limitAt safeT zeroT highT.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Notation limitAt := lin3e653_find.limitAt.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation frontOf := lin3w12_rowg.frontOf.
Local Notation rkind := lin3xe2_num.rkind.
Local Notation linkAt := lin3ya8_z_xt0_tall.linkAt.
Local Notation linksAt := lin3ya8_z_xt0_tall.linksAt.
Local Notation tollN := lin3w48_c_w24_two.tollN.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation freeAt := lin3xs6_z_w12_guards.freeAt.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation safeW := lin3ya0_z_w48_fast.safeE.
Local Notation zeroW := lin3ya0_z_w48_fast.zeroE.
Local Notation directW := lin3ya0_z_w48_fast.direct.
Local Notation walkB := lin3ya8_z_xv4_link.walkB.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation liftP := lin3f27_fold.liftP.
Local Notation limit := lin3e714_train.limit.
Local Notation run := lin3b2_rle.run.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Lemma lift_add n1 : forall n2 P,liftP n2 (liftP n1 P)=liftP (n1+n2) P.
Proof. induction n1 as [|a IH];intros n2 P;[reflexivity|]. exact (IH n2 (Pnx P)). Qed.
Theorem walk_app mg P f f1 f2 lo lo1 hi g1 g2 n1 n2 B1 B2 : lo1=lo+2*n2 -> walkB mg P f f1 lo1 hi g1 n1 B1 -> walkB (mg+Z.of_nat n1)%Z (liftP n1 P) f1 f2 lo (hi+g1) g2 n2 B2 ->
 walkB mg P f f2 lo hi (g1+g2) (n1+n2) (fun T=>B1 (B2 T)).
Proof.
 intros -> W1 W2 q s Q H. destruct (W1 q s ltac:(lia) H) as (o1 & l1 & e1 & q1 & R1 & M1 & A1 & A2 & D1).
 destruct (W2 q1 e1 ltac:(lia) M1) as (o2 & l2 & e2 & q2 & R2 & M2 & C1 & C2 & D2).
 do 3 eexists. exists q2. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ R1 R2)|].
 split;[rewrite <-lift_add;replace (mg+Z.of_nat (n1+n2))%Z with (mg+Z.of_nat n1+Z.of_nat n2)%Z by lia;exact M2|].
 split;[lia|]. split;[lia|]. intro T. rewrite D1,D2. reflexivity.
Qed.
Theorem link_walk mg (w:lin3f27_fold.rowD) f f' lo hi : let P:=let '(d,_,_,_,_):=w in dP d in linkAt mg w f f' -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowsGrow [w]+4<=limit P ->
 walkB mg P f f' lo hi (rowsGrow [w]) 1 (rowsRuns [w]).
Proof.
 destruct w as [[[[d r] u] m] v]. intros P L Lo Hi. subst P. cbn [lin3f27_fold.rowsGrow] in Hi|-*. rewrite Nat.add_0_r in *.
 pose proof (L f' lo hi [] ltac:(cbn [length];lia) Hi (lin3xs6_z_xb7_link.link_rows _ _ _ _ _ [] Logic.I)) as K.
 intros q s Q H. destruct (K q s Q H) as (o & l & e & q' & R & M & A1 & A2 & _ & D). exists o,l,e,q'.
 split;[exact R|]. split;[exact M|]. split;[exact A1|]. split;[cbn [lin3f27_fold.rowsGrow] in A2;rewrite Nat.add_0_r in A2;exact A2|exact D].
Qed.
Lemma walk_none mg P f lo hi : walkB mg P f f lo hi 0 0 (fun T=>T).
Proof.
 intros q s Q H. pose proof (lin3xs6_z_xb7_link.link_rows mg P f lo hi [] Logic.I q s ltac:(cbn [length];lia) H) as (o & l & e & q' & R & M & A1 & A2 & _ & D).
 exists o,l,e,q'. split;[exact R|]. split;[exact M|]. split;[exact A1|]. split;[exact A2|exact D].
Qed.
End WidthS.
