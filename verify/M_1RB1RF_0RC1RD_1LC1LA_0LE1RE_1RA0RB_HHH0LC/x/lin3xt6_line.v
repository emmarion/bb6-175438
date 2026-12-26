From L3 Require lin3e134_tok lin3e257_budget lin3e308_gate lin3e308_test lin3e395_band lin3e787_stop lin3h92_meter lin3h94_tail lin3v04_band lin3v04_pass lin3v20_room lin3v20_tail4 lin3x07_site lin3x28_fsite lin3x28_ftrail lin3x28_full lin3x38_tser lin3x38_tsite.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e92_inv.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e36_res lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Open Scope nat_scope.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
From L3 Require lin3xt6_core lin3xt6_route lin3xt6_three lin3xt6_gap lin3xt6_lser lin3xt6_lsite lin3x38_three lin3x38_band lin3x75_room lin3x03_tape lin3f27_link lin3e93_sweep.
(* lin3xt6_line: THE LINE (1 mod 4), stop CrossThree for the WHOLE range 160*1021 y < X <= 1280*1021 y (y = measuredL, X = 2^pK) with NO premise on the trail's head:
   a slack or full head goes through the old lin3x28_ftrail.full_exitO, a LEAN head through the one law lin3xt6_three.lean_route at the route (fold = line) of lin3xt6_route.route_even true.
   Exit front F1 for the lean head, the old frontFull otherwise; same size qeFull as the old stop Three.  New: 15/4 < R <= 5 with a lean head on the line. *)
Local Notation PK := lin3e35_kap.PK.
Local Notation P0K := lin3e35_kap.P0K.
Section Three.
Variables (n:nat) (CR:nat) (rootRow:lin3e257_budget.fields).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation hh := (S (S kk)).
Local Notation ii := (lin3e36_res.i0K ka+(lin3h94_tail.trailIndexO ka true hh-2)).
Local Notation u2 := (lin3h94_tail.turnsLeftO true (S n) (S (S kk))).
Local Notation frontFull := (lin3x28_full.frontFull n).
Local Notation qeFull := (lin3x28_full.qeFull n).
Lemma three_bandL : 7<=ka -> lin3h05_origin.first_dateO true ka<=QL -> lin3e787_stop.stopSpec ka jj dd lin3e787_stop.CrossThree -> lin3x28_fsite.fullBandO n true QL.
Proof.
 intros K FD (_ & M & _). unfold lin3x28_fsite.fullBandO. cbv zeta.
 pose proof (lin3e308_test.four_valid _ _ _ (lin3v20_tail4.large_line true n QL FD) (jj+2) (S dd) ltac:(clear;lia)) as V.
 pose proof (proj1 (lin3e308_gate.merge_amount ka (jj+2) (S dd) ltac:(clear - K;lia) V) M) as P.
 unfold lin3e308_gate.amount in P.
 pose proof (lin3e92_inv.valOKh_exp ka ltac:(clear - K;lia) _ _ V) as E.
 destruct (lin3v04_band.deficit_Y ka (jj+2) (2+S dd) ltac:(clear - K;lia) ltac:(clear;lia) E) as (z & Z0 & U & H3 & ->).
 rewrite Z0 in P.
 refine (lin3v04_band.edge_full _ _ z _ (proj1 (lin3e134_tok.A_big ka ltac:(clear - K;lia))) (lin3e134_tok.u_le ka ltac:(clear - K;lia)) U H3 _).
 clear - P K. pose proof (Z.pow_pos_nonneg 2 (pK ka) ltac:(lia) ltac:(unfold pK;lia)). lia.
Qed.
Lemma outL Ev Lc u t : lin3xt6_three.outW (lin3xt6_route.route_even true n Ev Lc) u t=3*PK ka+10+u*(PK ka+3)+t.
Proof. unfold lin3xt6_three.outW,lin3xt6_route.route_even. cbn [lin3xt6_route.rt_w]. unfold lin3h94_tail.tailSeedO. rewrite Ev,Lc. clear. lia. Qed.
Theorem pass_three_any : ka mod 4=1 -> 9<=ka -> lin3h05_origin.first_dateO true ka<=QL -> lin3e787_stop.stopSpec ka jj dd lin3e787_stop.CrossThree ->
 lin3x07_site.passF n (wid n) lin3f27_link.F1 (qeFull+lin3x03_tape.slack frontFull) \/ lin3x07_site.passF n (wid n) frontFull qeFull.
Proof.
 intros Irr K9 FD Test.
 assert (K:7<=ka) by (clear - K9;lia).
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & Count & Room2 & Fit & U4 & _).
 assert (N0:2*hh+4<=cntA (S n) true) by (clear - Room2;lia).
 assert (U2:4<=u2).
 { destruct (lin3h94_tail.turns_specO true (S n) hh N0) as (_ & L2).
   destruct (lin3h94_tail.turns_specO true (S n) (S hh) ltac:(clear - Room2;lia)) as (_ & L3).
   rewrite Lc in L2,L3. clear - L2 L3 U4. lia. }
 destruct (lin3xt6_lser.facts_threeL true n QL FD Room2 Test) as ((A4 & Xa & Ex & P2) & V2).
 assert (Ei:ii=jj+2).
 { pose proof FD as L. apply lin3h05_origin.correct_dateO in L. unfold lin3h94_tail.trailIndexO,lin3e368_origin.pairBase,lin3e368_origin.firstIndex,lin3h05_origin.pairsO,lin3e227_relay.nextEight,lin3h05_origin.indexO,lin3e36_res.i0K in *.
   pose proof (Nat.Div0.mul_div_le ka 2) as H. clear - L H K. cbn [lin3e368_origin.origin] in *. lia. }
 pose proof Test as (_ & (Two & _) & _).
 set (g0:=N.of_nat (lin3e220_choice.countM ka (jj+2) (2+S dd)+3)).
 assert (Rm:lin3v09_head.exactRoom ka ii (S dd) g0 /\ (lin3e93_sweep.p4 (P0K ka)<=Z.of_N (lin3v21_three.leanGap ka ii (S dd) g0))%Z /\ (lin3e37_lean.L6K ka<=g0)%N).
 { cbv zeta in Ex,P2. unfold g0. rewrite Ei in Ex,P2 |- *.
   destruct (lin3xt6_gap.room_any ka (jj+2) (S dd) K ltac:(clear;lia) Ex V2 P2 (proj2 Two)) as (U & V).
   split;[exact U|]. split;[exact V|]. apply (lin3xt6_gap.pay_any ka (jj+2) (S dd));first [exact K|exact V2|exact Ex|exact P2|exact (proj2 Two)|clear;lia]. }
 destruct Rm as (Rm & Lr & Pay).
 destruct (lin3xt6_lser.series_threeL true n QL g0 FD Room2 Test Rm Pay) as (([Ser|(Ser & T14)] & U1 & Sm & _) & _ & _).
 - right. intros FbN Rr c Bs.
   destruct (lin3xt6_lsite.tail_threeL true n FbN QL Rr c FD Count Room2 Fit K Test (three_bandL K FD Test) Bs)
     as (g & cr & Rt & mid & Run & Pg & H & At & (Rg & Cg & Bc & Cr & Rs) & _ & _ & Eg).
   change (g=g0) in Eg. subst g.
   destruct (lin3x28_ftrail.full_exitO true n FbN hh _ (S dd) g0 cr Rt Rr mid Ev Lc ltac:(clear - K;lia) Xa N0 Ser
     Sm U2 Pay Rg Cg Bc Cr Rs H At) as (dst & Run2 & Md).
   exists dst. exists 3. split;[exact (progress_trans _ _ _ _ Run Run2)|]. split;[left;reflexivity|].
   rewrite lin3x28_full.raw_full. unfold lin3x28_full.frontFull. revert Md. unfold lin3v04_pass.mergedR.
   destruct (Nat.even u2);intro Md;exact Md.
 - left. intros FbN Rr c Bs.
   destruct (lin3xt6_lsite.tail_threeL true n FbN QL Rr c FD Count Room2 Fit K Test (three_bandL K FD Test) Bs)
     as (g & cr & Rt & mid & Run & Pg & H & At & (Rg & Cg & Bc & Cr & Rs) & _ & _ & Eg).
   change (g=g0) in Eg. subst g.
   destruct (lin3xt6_three.lean_route true n (lin3xt6_route.route_even true n Ev Lc) FbN hh _ (S dd) g0 cr Rt Rr
     A4 Xa N0 ltac:(clear;lia) Sm U2 Ser T14 Cg Rg Lr Bc Cr H mid At) as (dst & Run2 & Md).
   exists dst. exists 3. split;[exact (progress_trans _ _ _ _ Run Run2)|]. split;[left;reflexivity|].
   rewrite Rs in Md. unfold lin3xt6_three.outP in Md. rewrite outL in Md. cbn [lin3x03_tape.slack]. rewrite Nat.add_0_r,lin3x28_full.raw_full. exact Md.
Qed.
End Three.
