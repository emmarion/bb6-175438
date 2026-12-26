(* lin3ya4_prop, by hand (stage lin3ya4): THE CHILD LEVEL AS A PRODUCT OF PROPOSITIONS, over the base lin3ya0: any stop x any root x any row two x any rows from three up.  No boolean, no level cap, no width.
   stop : StopK n fi hh cb, lin3xu1's StopM with its First part asked only of a First root (KidStop for a free root with the seed gap, KidStopO for an occupied root, StopAny for a First root).
   root : RootKid n fr, the root slot read into front fr, three classes; a First root is read from StopAny, so THE SEED GAP IS NOT ASKED OF IT.
   row two : TwoKid n mg fr3, read behind ANY front (paid, tight, unpaid at 1, 2, 3 mod 4).
   rows from three up : KidRows.
   child_product : the four together give the line entry.  HeadK / child_level : the same with root and row two not yet separated (the occupied root at date 3 mod 4 reads row two one call later and is stated there).
   A generalization of old theorems: no level, no step bound; nothing here says that the machine never halts. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3w41_band.
From L3 Require lin3ya8_z_xs9_part lin3ya8_z_xs9_head lin3ya8_z_xs9_lift lin3ya8_z_xs9_gone lin3ya0_z_xe9_kid lin3xe9_child lin3ya0_z_x92_level lin3ya0_z_xk0_kid lin3v23_head lin3xs6_z_v23_head lin3ex4_kid lin3ya0_z_ex4_kid lin3b2_rle lin3e223_place lin3e257_measured lin3e437_six lin3e504_hist lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e696_law lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e83_law lin3f18_sweep lin3f27_fold lin3f27_link lin3i22_rear lin3v05_end lin3v18_second lin3v19_floor lin3xs6_z_v23_chain lin3v23_head lin3xs6_z_v23_head lin3v23_low lin3v23_rows lin3xs6_z_v23_rows lin3v23_unpaid lin3w07_pair lin3w24_tight lin3xs6_z_w24_tight lin3xs6_z_w37_chain lin3w37_stop lin3w48_c_w12_level lin3w48_c_w14_facts lin3ya0_z_w48_c_w17_rest lin3ya0_z_w48_c_w17_step lin3ya0_z_w48_c_w24_two lin3w48_c_w37_level lin3w48_c_w41_level lin3x04_dec lin3xs6_z_x04_dec lin3xs6_z_x32_frame lin3y03_kid.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3ya0_z_y03_num lin3y03_gap lin3ya0_z_y03_gap lin3y03_level lin3xs6_z_y03_level lin3ya0_z_y03_level lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast.
From L3 Require lin3ya0_width.

From L3 Require lin3e38_lvl lin3f16_older lin3xt3_two lin3ya8_z_xt3_two lin3xt3_head lin3ya8_z_xt3_head lin3xv1_margin lin3xt3_kid lin3ya8_z_xt3_kid lin3x05_one lin3ya8_z_xs9_part lin3xs9_kid lin3ya8_z_xs9_kid lin3ya8_z_xs4_kid lin3ya8_z_xu1_kid lin3ya8_z_xu1_gone lin3ya4_two3 lin3xs6_z_v23_head lin3xs6_z_w24_tight lin3xs6_z_w56_head lin3xs6_z_v23_unpaid lin3xs6_z_f17_row.
Local Open Scope nat_scope.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation upperP := lin3e223_place.upperP.
Local Notation Pnx := lin3e20_zone.Pnx.
Local Notation secondD := lin3e437_six.secondD.
Local Notation initialUpper := lin3e554_source.initialUpper.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation botMg := lin3f27_link.botMg.
Local Notation botFront := lin3f27_link.botFront.
Local Notation rootFirst := lin3e695_law.rootFirst.
Local Notation rootCase := lin3e696_law.rootCase.
Local Notation seedGap := lin3f18_sweep.seedGap.
Local Notation limit := lin3e714_train.limit.
Local Notation tailRel := (list lin3b2_rle.run->nat->nat->nat->N->list lin3b2_rle.run->Prop).
Local Notation vK k := (lin3e729_caller.returnFields (secondD k) (initialUpper k) (horizonX k)).
Local Notation capped k := (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z.
Local Notation contact4 k := (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z.
Local Notation RootFrom := lin3ya8_z_xt3_head.RootFrom.
Local Notation TwoRead := lin3ya8_z_xt3_two.TwoRead.
Local Notation arriveE := lin3ya8_z_xt3_head.arriveE.
Local Notation arriveT := lin3ya8_z_xt3_head.arriveT.
Local Notation seedU := lin3xt3_head.seedU.
Local Notation seedB := lin3xt3_head.seedB.
Local Notation rootBottom := lin3e786_fields.rootBottom.
Local Notation occBottom := lin3x05_one.occBottom.
Local Notation KidHead := lin3ya8_z_xs4_kid.KidHead.
Local Notation KidHeadO := lin3ya8_z_xs4_kid.KidHeadO.
Local Notation KidRows := lin3ya8_z_xs4_kid.KidRows.
Local Notation lineStep := lin3ya8_z_xs4_kid.lineStep.
Local Notation HeadAny := lin3ya8_z_xs9_kid.HeadAny.
Local Notation StopM := lin3ya8_z_xu1_kid.StopM.
Local Notation MG n := (21+botMg (vK (level n)))%Z.
Local Notation FR n := (botFront FE (vK (level n))).
Definition none (n:nat) : nat := 0.
Local Opaque lin3e223_place.upperP rootDate lastTurn PK.
(* ROOT and row two together, and root alone *)
(* fi : the root's kind is First; the First part of the stop is asked for only then *)
Definition StopK n (fi:bool) hh cb : Prop := let k:=level n in
 (rootCase k (rootDate k) -> seedGap k -> lin3ya8_z_xs4_kid.KidStop n hh cb) /\ (rootDate k mod 2=1 -> capped k -> lin3x05_child.occGap k -> lin3ya8_z_xs4_kid.KidStopO n hh cb) /\
 (fi=true -> rootFirst k (rootDate k) -> lin3ya8_z_xs9_kid.StopAny n hh cb).
Lemma stop_all n fi hh cb : StopM n hh cb -> StopK n fi hh cb.
Proof. intros (A & B & D). exact (conj A (conj B (fun _=>D))). Qed.
Definition HeadK n (fi:bool) la lb mg fr : Prop := let k:=level n in let C:=rootDate k in
 (rootCase k C /\ seedGap k /\ KidHead n la lb mg fr) \/ (C mod 2=1 /\ capped k /\ lin3x05_child.occGap k /\ lin3w43_face.enterOcc n /\ KidHeadO n la lb mg fr) \/
 (fi=true /\ rootFirst k C /\ HeadAny n la lb mg fr).
Definition RootKid n (fi:bool) fr : Prop := let k:=level n in let C:=rootDate k in
 (rootCase k C /\ seedGap k /\ RootFrom n (arriveE k) (seedU k) (seedB k) fr) \/
 (C mod 2=1 /\ capped k /\ lin3x05_child.occGap k /\ lin3w43_face.enterOcc n /\ C+4<=lastTurn k /\ RootFrom n (arriveE k) (S C) (occBottom k) fr) \/
 (fi=true /\ rootFirst k C /\ RootFrom n (arriveT k) C (rootBottom k) fr).
Definition TwoKid n mg fr3 : Prop := forall fr,TwoRead n fr mg fr3.
Theorem child_level n0 z fi hh cb la lb mg fr (src:Q*tape) : let n:=S n0 in let k:=level n in k=z+7 -> k mod 4=0 -> 1<=z ->
 StopK n fi hh cb -> HeadK n fi la lb mg fr -> KidRows n z la lb mg fr -> c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> lineStep n z src.
Proof.
 intros n k Kz K4 Z1 (S1 & S2 & S3) [(RC & Sg & H)|[(Od & Ca & Og & En & H)|(Fb & Fi & H)]] Rw Start Nx.
 - exact (lin3ya8_z_xs4_kid.product_kid n0 z hh cb la lb mg fr src Kz K4 Z1 RC (S1 RC Sg) H Rw Start Nx).
 - exact (lin3ya8_z_xs4_kid.product_kid_occ n0 z hh cb la lb mg fr src Kz K4 Z1 En (S2 Od Ca Og) H Rw Start Nx).
 - exact (lin3ya8_z_xs9_kid.product_any n0 z hh cb la lb mg fr src Kz K4 Z1 Fi (S3 Fb Fi) H Rw Start Nx).
Qed.
Lemma to_any n (TD:tailRel) hh cb : lin3ya8_z_xs9_part.stopAny n TD hh cb -> lin3xt3_head.StopTo n TD hh cb (arriveT (level n)) (rootDate (level n)) (rootBottom (level n)).
Proof.
 intros Pass. unfold lin3xt3_head.StopTo. cbv zeta. intros U h a t g R Fb Td Pay. destruct (Pass U h a t g R Fb Td Pay) as (Lt & X).
 split;[exact (le_n _)|]. split;[exact (Nat.le_succ_diag_r _)|]. split;[exact Lt|exact X].
Qed.
Theorem head_split n z fi fr mg fr3 : level n=z+7 -> RootKid n fi fr -> TwoRead n fr mg fr3 -> HeadK n fi none none mg fr3.
Proof.
 intros Kz [(RC & Sg & R)|[(Od & Ca & Og & En & Cq & R)|(Fb & Fi & R)]] Two.
 - left. split;[exact RC|]. split;[exact Sg|]. exact (lin3ya8_z_xt3_kid.kid_head n z fr mg fr3 Kz R Two).
 - right. left. split;[exact Od|]. split;[exact Ca|]. split;[exact Og|]. split;[exact En|]. exact (lin3ya8_z_xt3_kid.kid_head_occ n z fr mg fr3 Kz Cq R Two).
 - right. right. split;[exact Fb|]. split;[exact Fi|]. intros TD hh cb (C0 & _) Stop. exists (3*upperP (level n)+9). split;[exact (le_n _)|].
   exact (lin3ya8_z_xt3_head.head_two n z TD hh cb _ _ _ fr mg fr3 Kz C0 (to_any n TD hh cb Stop) R Two).
Qed.
Theorem child_product n0 z fi hh cb fr mg fr3 (src:Q*tape) : let n:=S n0 in let k:=level n in k=z+7 -> k mod 4=0 -> 1<=z ->
 StopK n fi hh cb -> RootKid n fi fr -> TwoKid n mg fr3 -> KidRows n z none none mg fr3 -> c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> lineStep n z src.
Proof.
 intros n k Kz K4 Z1 Stp Ro Two Rw Start Nx. exact (child_level n0 z fi hh cb none none mg fr3 src Kz K4 Z1 Stp (head_split n z fi fr mg fr3 Kz Ro (Two fr)) Rw Start Nx).
Qed.
(* ROOTS *)
Lemma first_any n rc : let k:=level n in let C:=rootDate k in 7<=k -> C<lastTurn k -> (forall c,33<=c -> lin3ya8_z_xs9_part.rootAny n rc c) -> RootFrom n (arriveT k) C (rootBottom k) F1.
Proof.
 intros k C K Cq H. destruct (H 33 (le_n _)) as (_ & Rc & Root). change (2*upperP k+6<=rc<=3*upperP k+7) in Rc.
 unfold lin3ya8_z_xt3_head.RootFrom. cbv zeta. fold k C. intros U y e _ _ Low Hi A. rewrite Nat.sub_diag.
 assert (E2:2*(upperP k+3)<=S (lastTurn k-C)*(upperP k+3)) by (apply Nat.mul_le_mono_r;clear -Cq;lia).
 destruct (Root U y e ltac:(fold k;clear -Low E2;lia) Low ltac:(fold k;clear -Hi;lia) A) as (o & l & e' & Run & M & D).
 exists o,l,e',(y+rc). split;[exact Run|]. split;[exact M|]. split;[clear -Low E2 Rc;lia|]. split;[clear -Rc;lia|exact D].
Qed.
Lemma mod4 a : a mod 4=0 \/ a mod 4=1 \/ a mod 4=2 \/ a mod 4=3.
Proof. pose proof (Nat.mod_upper_bound a 4 ltac:(lia)). lia. Qed.
Theorem root_first n : let k:=level n in let C:=rootDate k in 7<=k -> 12<=C -> C+4<=lastTurn k -> rootFirst k C -> exists fr,RootKid n true fr.
Proof.
 intros k C K C12 Cq Fi. assert (Cq3:C+3<=lastTurn k) by (clear -Cq;lia). assert (Lt:C<lastTurn k) by (clear -Cq;lia).
 destruct (mod4 C) as [M|[M|[M|M]]];eexists;right;right;(split;[reflexivity|]);(split;[exact Fi|]).
 - exact (lin3ya8_z_xt3_head.first_01 n FE K C12 Cq3 (or_introl (conj M eq_refl))).
 - exact (lin3ya8_z_xt3_head.first_01 n FV K C12 Cq3 (or_intror (conj M eq_refl))).
 - exact (first_any n _ K Lt (fun c _=>lin3ya8_z_xs9_part.root_two n c K Fi C12 M)).
 - exact (first_any n _ K Lt (fun c Hc=>lin3ya8_z_xs9_part.root_three n c K ltac:(clear -Hc;lia) Fi C12 M Cq3)).
Qed.
(* a First root WITH the seed gap may also be read as an ordinary one (a stop that pays the budget only, not the toll) *)
Theorem root_first_gap n fi : let k:=level n in let C:=rootDate k in 7<=k -> 12<=C -> C+4<=lastTurn k -> rootFirst k C -> seedGap k -> exists fr,RootKid n fi fr.
Proof.
 intros k C K C12 Cq Fi Sg. assert (Cq3:C+3<=lastTurn k) by (clear -Cq;lia).
 destruct (mod4 C) as [M|[M|[M|M]]];eexists;left;(split;[left;exact Fi|]);(split;[exact Sg|]).
 - exact (lin3ya8_z_xt3_head.first_01E n FE K Fi C12 Cq3 (or_introl (conj M eq_refl))).
 - exact (lin3ya8_z_xt3_head.first_01E n FV K Fi C12 Cq3 (or_intror (conj M eq_refl))).
 - exact (lin3ya8_z_xt3_head.first_two n K Fi C12 M).
 - exact (lin3ya8_z_xt3_head.first_three n K Fi C12 M Cq3).
Qed.
Lemma gap_of k : ~rootFirst k (rootDate k) -> seedGap k. Proof. intros NF Fi. exfalso. exact (NF Fi). Qed.
Theorem root_extra n fi : let k:=level n in let C:=rootDate k in 7<=k -> 12<=C -> C+4<=lastTurn k -> ~rootFirst k C -> lin3e696_last.rootFull k C -> C mod 4=1 \/ C mod 4=3 -> exists fr,RootKid n fi fr.
Proof.
 intros k C K C12 Cq NF Fu [M|M];eexists;left;(split;[right;left;exact Fu|]);(split;[exact (gap_of k NF)|]).
 - exact (lin3ya8_z_xt3_head.seed_V n (2*upperP k+7) K Cq (lin3xt3_kid.gr1 _) (lin3xs6_z_x04_heads.child_root_extra n K NF Fu C12 M)).
 - exact (lin3ya8_z_xt3_head.seed_F n _ K (lin3xs6_z_w41_head.child_root_full3 n K NF Fu C12 M Cq)).
Qed.
Theorem root_void n fi : let k:=level n in let C:=rootDate k in 7<=k -> 12<=C -> C+4<=lastTurn k -> lin3e670_initial.rootEmpty k C -> C mod 4=0 \/ C mod 4=2 -> exists fr,RootKid n fi fr.
Proof.
 intros k C K C12 Cq RP M. pose proof (proj1 (lin3v15_empty.empty_not_first k C K RP)) as NF. destruct M as [M|M];eexists;left;(split;[right;right;exact RP|]);(split;[exact (gap_of k NF)|]).
 - exact (lin3ya8_z_xt3_head.seed_V n (upperP k+4) K Cq (lin3xt3_kid.gr2 _) (lin3xs6_z_x04_heads.child_root_empty n K RP C12 M)).
 - exact (lin3ya8_z_xt3_head.seed_1 n (3*upperP k+7) K Cq (lin3xt3_kid.gr3 _) (lin3xs6_z_x52_root.child_root_empty2 n K RP C12 M)).
Qed.
Lemma odd4 C a : C mod 4=a -> a=1 \/ a=3 -> C mod 2=1.
Proof. intros M A. pose proof (Nat.div_mod_eq C 4). pose proof (Nat.div_mod_eq C 2). pose proof (Nat.mod_upper_bound C 2 ltac:(lia)). lia. Qed.
Theorem root_occ n fi : let k:=level n in let C:=rootDate k in 7<=k -> 12<=C -> C+4<=lastTurn k -> C mod 4=1 -> capped k -> contact4 k -> lin3w43_face.enterOcc n -> lin3x05_child.occGap k -> RootKid n fi F1.
Proof.
 intros k C K C12 Cq M Ca Cc En Og. right. left. split;[exact (odd4 C 1 M (or_introl eq_refl))|]. split;[exact Ca|]. split;[exact Og|]. split;[exact En|]. split;[exact Cq|].
 exact (lin3ya8_z_xt3_head.occ_one n K C12 M Cc Cq).
Qed.
(* ROW TWO *)
Local Transparent lin3e786_switch.secondOut.
Theorem two_second n z : let k:=level n in k=z+7 -> lin3e786_switch.secondToll k=true -> 0<wideMarker (secondD k) (initialUpper k) (finalK k) -> lin3ya8_z_xs9_kid.rowTwo n -> TwoKid n (MG n) (FR n).
Proof.
 intros k Kz St Wm SE fr. assert (K:7<=k) by (clear -Kz;lia).
 pose proof (lin3ya8_z_xs9_kid.second_of n z Kz (match fr with F1 => true | _ => false end) SE) as (R3 & Sec). cbv zeta in Sec. fold k in Sec.
 unfold lin3ya8_z_xt3_two.TwoRead. cbv zeta. fold k. split;[exact R3|]. intros U y e (Y1 & Y2) A.
 assert (Cq:rootDate k<=P0K k) by (pose proof (lin3xv1_margin.root_margin k K);pose proof (lin3f16_older.last_small k);lia).
 assert (Mc:finalK k<=rootDate k) by (unfold lin3e668_law.finalCall;pose proof (Nat.Div0.mul_div_le (rootDate k-12) 4);lia).
 assert (F976:976<=upperP k) by exact (proj1 (lin3e38_lvl.regPL k 1 ltac:(lia))).
 assert (Lim:y+finalK k<=limit (Pnx (upperP k))).
 { clear -Y2 Mc Cq. unfold limit in *. Local Transparent lin3e223_place.upperP PK. unfold upperP,Pnx,PK in *. rewrite Nat.pow_2_r in *. nia. }
 Local Opaque lin3e223_place.upperP PK.
 destruct (lin3xs6_z_v23_head.second_gaps_front 21 k (rootDate k) fr y e ltac:(lia) K ltac:(clear -Y1 F976;lia) Lim A) as (o1 & l1 & e1 & Run1 & M1 & W1 & D1).
 set (w:=wideMarker (secondD k) (initialUpper k) (finalK k)) in *.
 assert (Ga:lin3f27_link.gapAdj fr w<=1 /\ lin3f27_link.afterGaps fr w=(match fr with F1 => F1 | _ => FE end)) by (destruct w;[inversion Wm|destruct fr;cbn;split;try reflexivity;lia]).
 destruct Ga as (Ga & Af). rewrite Af in M1.
 assert (Y3:4*upperP k+45<=y+w-lin3f27_link.gapAdj fr w<=limit (upperP k)+upperP k+2+finalK k/2) by (clear -Y1 Y2 W1 Wm Ga;lia).
 assert (M1':lin3xs6_z_f17_row.rowAt 21 (Pnx (upperP k)) (match fr with F1 => true | _ => false end) (y+w-lin3f27_link.gapAdj fr w) 3 e1) by (destruct fr;exact M1).
 destruct (Sec _ e1 Y3 M1') as (o2 & l2 & e2 & y2 & Run2 & M2 & W2 & D2).
 exists (fun s=>o1 (o2 s)),(l1+l2),e2,y2. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact M2|]. split.
 { unfold lin3xt3_two.twoGrow. cbv zeta. clear -W2 W1 Ga Wm. revert W2. generalize (S (finalK k-horizonX k)*(Pnx (upperP k)+3)). intros. lia. }
 unfold lin3e786_switch.secondOut. cbv zeta. fold k. rewrite St. rewrite D1,<-(D2 U). reflexivity.
Qed.
(* THE OCCUPIED ROOT AT DATE 3 mod 4 reads row two one call later: only with a row two that is paid (or whose last marker is gone) *)
Theorem head_occ_three n z fi : let k:=level n in let C:=rootDate k in k=z+7 -> 12<=C -> C+4<=lastTurn k -> C mod 4=3 -> capped k -> contact4 k -> lin3w43_face.enterOcc n -> lin3x05_child.occGap k ->
 lin3e786_switch.secondToll k=true -> lin3xs6_z_w56_head.childSecondX n (MG n) (FR n) -> HeadK n fi lin3v23_rows.lowaS lin3v23_head.lowbZ (MG n) (FR n).
Proof.
 intros k C Kz C12 Cq M Ca Cc En Og St Sec. right. left. split;[exact (odd4 C 3 M (or_intror eq_refl))|]. split;[exact Ca|]. split;[exact Og|]. split;[exact En|].
 intros TD hh cb (C0 & _) St9. exists (6*upperP k+18). split;[exact (le_n _)|]. exact (lin3ya8_z_xu1_gone.head_gone3X n z TD hh cb Kz C0 St9 M C12 Cc Cq St Sec).
Qed.
End WidthS.
