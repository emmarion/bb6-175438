From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e108_l1s lin3e112_join lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e37_lean lin3e38_lvl lin3e437_six lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e690_price lin3e695_law lin3e696_law lin3e699_guard lin3e705_end lin3e706_join lin3e706_single lin3e714_reserve lin3e714_train lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_seed lin3e93_sweep lin3f10_guard lin3f16_older lin3f27_fold lin3f27_link lin3f40_pay lin3f55_rows lin3f79_base lin3f80_f55_rows lin3i06_rear lin3i22_rear lin3r_rules lin3v18_second lin3v19_floor lin3v19_hbot lin3v22_root lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows lin3v23_unpaid lin3w07_pair lin3w37_chain lin3w37_stop lin3x04_dec lin3x04_heads lin3x52_root.
From L3 Require Import lin3e785_join lin3e786_test lin3e756_wide.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e35_kap lin3e38_lvl lin3e223_place lin3e659_bound lin3e671_law lin3e714_reserve lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e695_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3f16_older lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e695_law lin3e671_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e668_law lin3e37_lean lin3e786_switch lin3f10_guard lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start lin3e714_train lin3f16_older lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper p4 lin3e111_marg.BQ.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e696_law lin3e671_law lin3e786_switch lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap lin3e705_end lin3e699_guard lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e705_end lin3e706_single lin3e706_join lin3e112_join lin3f10_guard lin3e714_reserve lin3e659_bound lin3e787_seed lin3e714_train lin3f16_older lin3e696_law lin3e695_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e786_switch lin3e668_law lin3f16_older lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
From L3 Require Import lin3e729_caller lin3f27_link lin3f27_fold lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3e20_zone lin3e785_join lin3e756_wide lin3f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test lin3e695_law lin3e705_end.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3f55_rows lin3f27_link lin3e659_bound lin3e729_caller lin3f27_fold lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3f40_pay lin3f27_link lin3v19_hbot.
From L3 Require lin3xt3_two lin3x05_one lin3x05_word lin3x05_guard lin3ex4_ostop lin3x04_heads lin3x52_root lin3w41_head lin3w14_stop lin3v06_coarse lin3v05_band lin3w39_tight lin3w14_head lin3i06_rear.
(* lin3xt3_head (work/lin3xt3): THE CHILD'S HEAD AS A PRODUCT: a stop (the counter arrives in front of the root slot), a root pass (any class) and a reading of row two, three separate parts.
   StopTo : the arrival, in any form A;  RootFrom : the root slot read from that arrival into front fr;  TwoRead (lin3xt3_two) : row two.  Not a statement that the machine never halts. *)
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation tailRel := (list run->nat->nat->nat->N->list run->Prop).
Local Notation rootFirst := lin3e695_law.rootFirst.
Local Notation secondOut := lin3e786_switch.secondOut.
Local Notation TwoRead := lin3xt3_two.TwoRead.
Definition arriveE k (y:nat) e : Prop := margin 19 (p4 (upperP k)) KE 0 y 3 e.
Definition arriveT k (y:nat) e : Prop := arriveE k y e \/ lin3w14_stop.tightRoot k /\ margin 19 (p4 (upperP k)) KV 0 (S y) 3 e.
Definition StopTo n (TD:tailRel) (hh cb:nat) (A:nat->_->Prop) (u:nat) (base:list run->list run) : Prop :=
 let m':=S n in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 forall U h a t g R Fb,TD U h a t g R -> (L6K k<=g)%N ->
 C<=u /\ u<=S C /\ u<q /\ exists e y obj len,
  lin3f79_base.StepOKL (scE m' Fb) obj len e /\ A y e /\
  turnsLeft m' hh*(PK k+3)+S (q-u)*(P+3)+cb<=y /\ y<=turnsLeft m' hh*(PK k+3)+S (q-u)*(P+3)+cb+3+2*P0K k /\
  incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den (base U) 0inf).
Definition RootFrom n (A:nat->_->Prop) (u:nat) (base:list run->list run) fr : Prop :=
 let k:=level n in let q:=lastTurn k in let C:=lin3e671_law.rootDate k in let P:=upperP k in
 forall U y e,C<=u -> u<q -> S (q-u)*(P+3)+33<=y -> y+4*P+16<=limit P -> A y e ->
 exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\ frontAt 21 (Pnx P) fr y' e' /\ 4*P+45<=y' /\ y+(u-C)*(P+3)<=y'<=y+(u-C)*(P+3)+3*P+9 /\
  den (base U) 0inf=obj (den (secondOut k C U) 0inf).
Theorem head_two n z (TD:tailRel) hh cb A u base fr mg3 fr3 : let k:=level n in
 k=z+7 -> 33<=cb<=4*PK k+9 -> StopTo n TD hh cb A u base -> RootFrom n A u base fr -> TwoRead n fr mg3 fr3 ->
 lin3w37_chain.childHeadX (fun _=>0) (fun _=>0) n TD hh (3*upperP k+9) cb mg3 fr3.
Proof.
 intros k Kz C0 Pass Root Two. assert (K7:7<=k) by lia. unfold lin3w37_chain.childHeadX. cbv zeta. fold k.
 set (q:=lastTurn k). set (C:=lin3e671_law.rootDate k). set (P:=upperP k).
 intros U h a t g R Fb Td Pay.
 destruct (Pass U h a t g R Fb Td Pay) as (Cu & Uc & Uq & e & y & obj & len & Run & Rw & Low & Up & I).
 fold k q C P in Cu,Uc,Uq,Run,Rw,Low,Up,I.
 set (uu:=turnsLeft (S n) hh) in *.
 pose proof (turns_small n hh) as U1. fold k uu in U1.
 pose proof (last_small k) as Ls. fold q in Ls.
 destruct (lin3v06_coarse.dates_digits n z Kz) as (_ & CH & _). cbv zeta in CH. fold k C in CH.
 destruct (lin3v05_band.top_facts k z Kz) as (HF & _). cbv zeta in HF.
 assert (Tq:S (q-u)<=P0K k+1) by lia.
 pose proof (proj1 (regPL k 1 ltac:(lia))) as F1'. change (976<=P) in F1'.
 assert (EP:P=4*PK k+8) by (unfold P,upperP,Pnx;lia).
 assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
 assert (Yhi:y+4*P+16<=limit P).
 { unfold limit. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1.
   pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2.
   clear -Up M1 M2 EP EK C0 F1'. nia. }
 destruct (Root U y e Cu Uq ltac:(fold k q P;clear -Low C0;lia) Yhi Rw) as (o2 & l2 & e2 & y2 & Path & Mg & Y4 & Wy & I2).
 fold k q C P in Path,Mg,Y4,Wy,I2.
 destruct Two as (R3 & Two). fold k P in Two.
 assert (Vu:(u-C)*(P+3)<=P+3) by (assert (V:u-C<=1) by (clear -Uc;lia);pose proof (Nat.mul_le_mono_r _ _ (P+3) V);lia).
 assert (EQ:S (q-C)*(P+3)=S (q-u)*(P+3)+(u-C)*(P+3)) by (rewrite <-Nat.mul_add_distr_r;f_equal;clear -Cu Uq;lia).
 destruct (Two U y2 e2 ltac:(clear -Y4 Wy Vu Yhi;lia) Mg) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3).
 fold C in D3. unfold lin3xt3_two.twoGrow in W3. fold C P in W3.
 exists e3,y3,(fun zz:side=>obj (o2 (o3 zz))),(len+(l2+l3)).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path Run3))|].
 split;[exact R3|]. split;[exact M3|].
 assert (Y3:y2<=limit P+P+2) by (clear -Wy Vu Yhi;lia).
 split.
 { unfold lin3v23_chain.low10R,baseH. cbv zeta. fold k q C P uu.
   split;[apply Nat.max_lub;[clear;lia|clear -Low Wy EQ W3;lia]|clear -Y3 W3;lia]. }
 split;[unfold baseH;cbv zeta;fold k q C P uu;clear -Up Wy EQ W3;lia|].
 rewrite I,I2,D3. reflexivity.
Qed.
(* STOPS *)
Definition seedU k : nat := if first_dec k (lin3e671_law.rootDate k) then lin3e671_law.rootDate k else S (lin3e671_law.rootDate k).
Definition seedB k (U:list run) := snd (lin3e787_seed.seedAt k U).
Lemma seed_le k : seedU k<=S (lin3e671_law.rootDate k).
Proof. unfold seedU. destruct (first_dec k (lin3e671_law.rootDate k)); generalize (lin3e671_law.rootDate k);intro;lia. Qed.
Lemma seed_u k U : fst (fst (lin3e787_seed.seedAt k U))=seedU k.
Proof.
 unfold seedU. destruct (first_dec k (lin3e671_law.rootDate k)) as [F|NF].
 - unfold lin3e787_seed.seedAt. cbv zeta. destruct (first_dec k (lin3e671_law.rootDate k)) as [_|X];[reflexivity|contradiction].
 - exact (lin3x04_heads.seed_date k U NF).
Qed.
Theorem to_seed n TD hh cb : lin3w37_stop.childStopX n TD hh cb -> StopTo n TD hh cb (arriveE (level n)) (seedU (level n)) (seedB (level n)).
Proof.
 intros Pass. unfold StopTo. cbv zeta. intros U h a t g R Fb Td Pay. pose proof (seed_u (level n) U) as Eu. unfold seedB.
 destruct (lin3e787_seed.seedAt (level n) U) as [[u j] base] eqn:Seed. cbn [fst snd] in Eu|-*.
 destruct (Pass U h a t g R Fb u j base Seed Td Pay) as (Cu & Lt & X). subst u.
 split;[exact Cu|]. split;[exact (seed_le (level n))|]. split;[exact Lt|exact X].
Qed.
Theorem to_occ n TD hh cb : let k:=level n in S (lin3e671_law.rootDate k)<lastTurn k -> lin3ex4_ostop.childStopOX n TD hh cb -> StopTo n TD hh cb (arriveE k) (S (lin3e671_law.rootDate k)) (lin3x05_one.occBottom k).
Proof.
 intros k Lt Pass. unfold StopTo. cbv zeta. intros U h a t g R Fb Td Pay. split;[exact (Nat.le_succ_diag_r _)|]. split;[exact (Nat.le_refl _)|]. split;[exact Lt|exact (Pass U h a t g R Fb Td Pay)].
Qed.
(* ROOTS, first class *)
Lemma seed_first k : rootFirst k (lin3e671_law.rootDate k) -> seedU k=lin3e671_law.rootDate k /\ forall U,seedB k U=lin3e786_fields.rootBottom k U.
Proof.
 intros F. unfold seedU,seedB,lin3e787_seed.seedAt. cbv zeta. destruct (first_dec k (lin3e671_law.rootDate k)) as [_|X];[split;reflexivity|contradiction].
Qed.
Lemma room4 n : let k:=level n in let P:=upperP k in 7<=k -> 976<=P /\ P=4*PK k+8.
Proof. intros k P K. split;[exact (proj1 (regPL k 1 ltac:(lia)))|unfold P,upperP,Pnx;lia]. Qed.
Theorem first_two n : let k:=level n in let C:=lin3e671_law.rootDate k in 7<=k -> rootFirst k C -> 12<=C -> C mod 4=2 -> RootFrom n (arriveE k) (seedU k) (seedB k) F1.
Proof.
 intros k C K7 First L12 Ph. unfold RootFrom. cbv zeta. fold k C. destruct (seed_first k First) as (-> & Eb). fold C.
 set (q:=lastTurn k). set (P:=upperP k). intros U y e _ Lt Low Hi A. rewrite Nat.sub_diag,Eb.
 assert (E2:2*(P+3)<=S (q-C)*(P+3)) by (apply Nat.mul_le_mono_r;lia).
 destruct (proj2 (proj2 (lin3v19_hbot.child_root_twoH n 33 K7 First L12 Ph)) U y e ltac:(fold k P;clear -Low E2;lia) Low ltac:(fold k P;clear -Hi;lia) A) as (o & l & e' & Run & M & D).
 exists o,l,e',(y+(2*P+6)). split;[exact Run|]. split;[exact M|]. split;[clear -Low E2;lia|]. split;[clear;lia|exact D].
Qed.
Theorem first_three n : let k:=level n in let C:=lin3e671_law.rootDate k in 7<=k -> rootFirst k C -> 12<=C -> C mod 4=3 -> C+3<=lastTurn k -> RootFrom n (arriveE k) (seedU k) (seedB k) F1.
Proof.
 intros k C K7 First L12 Ph Cq. unfold RootFrom. cbv zeta. fold k C. destruct (seed_first k First) as (-> & Eb). fold C.
 set (q:=lastTurn k). set (P:=upperP k). intros U y e _ Lt Low Hi A. rewrite Nat.sub_diag,Eb.
 assert (E2:2*(P+3)<=S (q-C)*(P+3)) by (apply Nat.mul_le_mono_r;lia).
 destruct (proj2 (proj2 (lin3v19_hbot.child_root_threeH n 33 K7 ltac:(lia) First L12 Ph Cq)) U y e ltac:(fold k P;clear -Low E2;lia) Low ltac:(fold k P;clear -Hi;lia) A) as (o & l & e' & Run & M & D).
 exists o,l,e',(y+(3*P+7)). split;[exact Run|]. split;[exact M|]. split;[clear -Low E2;lia|]. split;[clear;lia|exact D].
Qed.
(* dates 0 and 1 mod 4, from either arrival (a tight root included) *)
Theorem first_01 n fr : let k:=level n in let C:=lin3e671_law.rootDate k in 7<=k -> 12<=C -> C+3<=lastTurn k ->
 C mod 4=0 /\ fr=FE \/ C mod 4=1 /\ fr=FV -> RootFrom n (arriveT k) C (lin3e786_fields.rootBottom k) fr.
Proof.
 intros k C K7 L12 Cq Ph. unfold RootFrom. cbv zeta. fold k C.
 set (q:=lastTurn k). set (P:=upperP k). intros U y e _ Lt Low Hi A. rewrite Nat.sub_diag.
 assert (E4:4*(P+3)<=S (q-C)*(P+3)) by (apply Nat.mul_le_mono_r;unfold q;lia).
 destruct (room4 n K7) as (F & EP). fold k P in F,EP.
 assert (Y4:Pnx P+36<=y) by (clear -Low E4 EP F;unfold Pnx;lia). assert (Y3:y+3*P+12<=limit P) by (clear -Hi;lia).
 assert (H:exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\ frontAt (19+1) (Pnx P) fr y' e' /\ y<=y'<=y+3*P+9 /\
   den (lin3e786_fields.rootBottom k U) 0inf=obj (den (secondOut k C U) 0inf)).
 { destruct Ph as [(M & ->)|(M & ->)];[exact (lin3w39_tight.root_bottom_T0 k U y e K7 L12 M Y4 Y3 A)|exact (lin3w14_head.root_bottom_T k U y e K7 L12 M Y4 Y3 A)]. }
 destruct H as (o & l & e' & y' & Run & Mg & W & D). exists o,l,e',y'. split;[exact Run|].
 split;[exact (lin3i06_rear.margin_mono (19+1) 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) Mg)|]. split;[clear -W Low E4;lia|]. split;[clear -W;lia|exact D].
Qed.
Lemma from_weaken n (A B:nat->_->Prop) u base fr : (forall y e,A y e -> B y e) -> RootFrom n B u base fr -> RootFrom n A u base fr.
Proof. intros H R U y e I1 I2 I3 I4 I5. exact (R U y e I1 I2 I3 I4 (H y e I5)). Qed.
Theorem first_01E n fr : let k:=level n in let C:=lin3e671_law.rootDate k in 7<=k -> rootFirst k C -> 12<=C -> C+3<=lastTurn k ->
 C mod 4=0 /\ fr=FE \/ C mod 4=1 /\ fr=FV -> RootFrom n (arriveE k) (seedU k) (seedB k) fr.
Proof.
 intros k C K7 First L12 Cq Ph. destruct (seed_first k First) as (E & Eb). rewrite E.
 intros U y e I1 I2 I3 I4 A. rewrite Eb. exact (first_01 n fr K7 L12 Cq Ph U y e I1 I2 I3 I4 (or_introl A)).
Qed.
(* roots that are not first: S, S2 and F of the older stages *)
Lemma not_first n gr mg X j fr : let k:=level n in let C:=lin3e671_law.rootDate k in let P:=upperP k in 7<=k -> C+4<=lastTurn k -> ~rootFirst k C -> P+3<=gr<=4*P+12 -> (1<=mg<=21)%Z ->
 (forall U y e,Pnx P+36<=y -> y+4*P+16<=limit P -> margin 19 (p4 P) KE 0 y 3 e ->
  exists obj len e',lin3f79_base.StepOKL e obj len e' /\ margin mg (p4 (Pnx P)) X j (y+gr) 3 e' /\ den (seedB k U) 0inf=obj (den (secondOut k C U) 0inf)) ->
 (forall y e,margin 21 (p4 (Pnx P)) X j y 3 e -> frontAt 21 (Pnx P) fr y e) -> RootFrom n (arriveE k) (seedU k) (seedB k) fr.
Proof.
 intros k C P K7 Cq NF Gr Mg H Fr. unfold RootFrom. cbv zeta. fold k C P.
 assert (Es:seedU k=S C) by (unfold seedU;fold C;destruct (first_dec k C);[contradiction|reflexivity]). rewrite Es.
 set (q:=lastTurn k) in *. intros U y e _ Lt Low Hi A.
 assert (E4:4*(P+3)<=S (q-S C)*(P+3)) by (apply Nat.mul_le_mono_r;lia).
 destruct (room4 n K7) as (F & EP). fold k P in F,EP.
 assert (Y4:Pnx P+36<=y) by (clear -Low E4 EP F;unfold Pnx;lia).
 destruct (H U y e Y4 Hi A) as (o & l & e' & Run & M & D). exists o,l,e',(y+gr). split;[exact Run|].
 split;[exact (Fr _ _ (lin3i06_rear.margin_mono mg 21 _ _ _ _ _ _ Mg (lin3f27_link.p4_nonneg _) M))|].
 replace (S C-C) with 1 by lia. split;[clear -Low E4;lia|]. split;[clear -Gr;lia|exact D].
Qed.
Lemma room34 y P L : y+4*P+16<=L -> y+3*P+12<=L. Proof. lia. Qed.
Theorem seed_V n gr : let k:=level n in 7<=k -> lin3e671_law.rootDate k+4<=lastTurn k -> upperP k+3<=gr<=4*upperP k+12 -> lin3x04_heads.childRootS n gr -> RootFrom n (arriveE k) (seedU k) (seedB k) FV.
Proof.
 intros k K7 Cq Gr (NF & H). refine (not_first n gr 20 _ _ FV K7 Cq NF Gr ltac:(lia) _ (fun y e M=>M)).
 intros U y e Y Hi A. exact (H U y e Y (room34 _ _ _ Hi) A).
Qed.
Theorem seed_1 n gr : let k:=level n in 7<=k -> lin3e671_law.rootDate k+4<=lastTurn k -> upperP k+3<=gr<=4*upperP k+12 -> lin3x52_root.childRootS2 n gr -> RootFrom n (arriveE k) (seedU k) (seedB k) F1.
Proof.
 intros k K7 Cq Gr (NF & H). refine (not_first n gr 20 _ _ F1 K7 Cq NF Gr ltac:(lia) _ (fun y e M=>M)).
 intros U y e Y Hi A. exact (H U y e Y (room34 _ _ _ Hi) A).
Qed.
Theorem seed_F n rc : let k:=level n in 7<=k -> lin3w41_head.childRootF n rc -> RootFrom n (arriveE k) (seedU k) (seedB k) F1.
Proof.
 intros k K7 (NF & Rc & Cq & H). fold k in NF,Rc,Cq,H. refine (not_first n (rc+(upperP k+3)) 21 _ _ F1 K7 Cq NF ltac:(fold k;lia) ltac:(lia) _ (fun y e M=>M)).
 intros U y e Y Hi A. rewrite Nat.add_assoc. exact (H U y e Y Hi A).
Qed.
Theorem occ_one n : let k:=level n in let C:=lin3e671_law.rootDate k in 7<=k -> 12<=C -> C mod 4=1 -> (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z -> C+4<=lastTurn k ->
 RootFrom n (arriveE k) (S C) (lin3x05_one.occBottom k) F1.
Proof.
 intros k C K7 L12 Ph X Cq. unfold RootFrom. cbv zeta. fold k C. set (q:=lastTurn k) in *. set (P:=upperP k) in *. intros U y e _ Lt Low Hi A.
 assert (E4:4*(P+3)<=S (q-S C)*(P+3)) by (apply Nat.mul_le_mono_r;lia).
 destruct (room4 n K7) as (F & EP). fold k P in F,EP.
 assert (Y4:Pnx P+36<=y) by (clear -Low E4 EP F;unfold Pnx;lia).
 destruct (lin3x05_word.occ_bottom k U y e K7 L12 Ph X Y4 ltac:(fold P;clear -Hi;lia) A) as (o & l & e' & Run & M & D).
 exists o,l,e',(y+2*P+6). split;[exact Run|]. split;[exact M|]. replace (S C-C) with 1 by lia. split;[clear -Low E4;lia|]. split;[clear;lia|exact D].
Qed.
