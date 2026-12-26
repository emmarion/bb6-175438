From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xu1_gone lin3xt1_two lin3xt1_kid lin3xh1_reg lin3x05_shape lin3xo5_root lin3x05_cross lin3w23_marker lin3w48_c_w14_dec lin3xs4_kid lin3xs9_kid lin3xs9_reg lin3xs9_part lin3xt6_kid lin3xp0_reg lin3xp0_stop lin3b2_rle lin3e223_place lin3e257_measured lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e695_law lin3e696_last lin3e696_law lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e83_law lin3e9_unit lin3ex4_head lin3ex4_kid lin3ex4_ohead lin3ex4_ostop lin3ex4_wide lin3f01_site lin3f03_guard lin3f18_sweep lin3f27_link lin3i22_rear lin3r_rules lin3v05_end lin3v15_empty lin3v18_second lin3v19_floor lin3v19_hbot lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows lin3v23_unpaid lin3w07_pair lin3w23_marker lin3w37_chain lin3w37_stop lin3w41_band lin3w41_head lin3w43_face lin3w48_c_w12_level lin3w48_c_w14_facts lin3w48_c_w37_level lin3w48_c_w41_level lin3w48_fast lin3w56_head lin3x04_dec lin3x04_heads lin3x04_stop lin3x05_case lin3x05_child lin3x05_guard lin3x05_law lin3x05_site lin3x32_frame lin3x52_root lin3x92_level lin3xe9_child lin3xe9_kid lin3xh1_contact lin3xh1_root lin3xj5_kid lin3xk0_kid lin3xs4_kstep lin3xs4_ostop lin3xs4_two lin3y03_kid lin3y03_num.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3y03_gap lin3y03_level lin3w48_fast.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation pK := lin3e83_law.pK.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation childT := lin3w48_c_w14_facts.childT.
Local Notation childOutR := lin3v23_chain.childOutR.
Local Notation handOKR := lin3v23_low.handOKR.
Local Notation resOf := lin3v19_floor.resOf.
Local Notation upperP := lin3e223_place.upperP.
Local Notation secondD := lin3e437_six.secondD.
Local Notation initialUpper := lin3e554_source.initialUpper.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation botMg := lin3f27_link.botMg.
Local Notation botFront := lin3f27_link.botFront.
Local Notation rootFirst := lin3e695_law.rootFirst.
Local Notation rootCase := lin3e696_law.rootCase.
Local Notation seedGap := lin3f18_sweep.seedGap.
Local Notation tailRel := (list lin3b2_rle.run->nat->nat->nat->N->list lin3b2_rle.run->Prop).
Local Notation vK k := (lin3e729_caller.returnFields (secondD k) (initialUpper k) (horizonX k)).
Local Notation lastMark k u := (wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) u).
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.
Local Notation entryPrices k z := (lin3e785_join.entryPrices k z lin3e756_wide.Inner).
Local Opaque lin3e223_place.upperP lin3e671_law.rootDate lastTurn PK.
From L3 Require Import lin3ex4_kid.
(* lin3xu1_kid (work/lin3xu1/gen_kid.py): THE PARTS OF A CHILD LEVEL, each with its own test.
   partsK = sizeT, rootT, rowsT: lin3y03_level.commonT WITHOUT its stop test.  kidStopM = the stops of lin3xs4_kid.kidStopT, or CrossThree with a lean head (lin3xp0_reg.threeWideT, law lin3xt6_kid; the stop label is then ignored).
   A stop is one pair (hh,cb) with a law for each kind of root: free (KidStop), occupied (KidStopO), First without the seed gap (lin3xs9_kid.StopAny). *)
Local Notation childHeadX := lin3w37_chain.childHeadX.
Local Notation childRowsW := lin3w37_chain.childRowsW.
Local Notation contact4 k := (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z.
Local Notation capped k := (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z.
From L3 Require Import lin3xs4_kid.
Section Reg.
Variables (n0 z:nat) (r:RegLevel).
Local Notation k := (level (S n0)).
Local Notation C := (rootDate k).
Local Notation q := (lastTurn k).
Local Notation X := (scaleT k).
Local Notation F := (callZ r).
Local Notation U2 := (row 0 r).
Local Notation U3 := (row 1 r).
Local Notation U4 := (row 2 r).
Local Notation us := (above z r).

Definition partsK : bool := sizeT k z r &&& rootT k (gR r) (gC r) &&& rowsT k z r.
Lemma common_parts : commonT n0 z r=true -> stopT k (gS r) (gQ r)=true /\ partsK=true.
Proof. intro H. unfold commonT in H. cbv zeta in H. apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (Sz & St). split;[exact St|]. unfold partsK. rewrite Sz,Ro,Rw. reflexivity. Qed.
Lemma parts_ok : partsK=true -> Z.of_nat q=gQ r ->
 (k=z+7 /\ 1<=z /\ (Z.of_nat z+16<=1000000)%Z) /\ (Z.of_nat C=gC r /\ Z.of_nat q=gQ r /\ C+3<=q /\ 2*(8*k+64)<=C) /\ (64<=pK k)%Z /\ rootP k (gR r) /\
 pK k=X /\ Z.of_nat (finalK k)=F /\ (rowsP n0 z r) /\ lin3w48_c_w12_level.fronts U4 us z=F1.
Proof.
 intros H VQ. unfold partsK in H. apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (Sz & Ro).
 unfold sizeT in Sz. do 7 (apply both in Sz;let A:=fresh "A" in destruct Sz as (Sz & A)). clear A A0. apply Nat.eqb_eq in Sz. apply Nat.leb_le in A5. apply Z.leb_le in A1,A2,A3,A4.
 assert (K:7<=k) by (clear - Sz;lia).
 destruct (root_ok k (gR r) (gC r) K Ro) as (V & P & RP).
 split;[exact (conj Sz (conj A5 A4))|]. split;[split;[exact V|split;[exact VQ|split;[clear - V VQ A2;lia|clear - V A3;lia]]]|]. split;[exact P|]. split;[exact RP|].
 split;[exact (scale_ok k)|]. split;[exact (final_ok k (gC r) ltac:(clear - A3;lia) V)|].
 unfold rowsT in Rw. cbv zeta in Rw. apply both in Rw. destruct Rw as (Fr & Rw). split;[|exact (front_ok _ _ _ Fr)].
 unfold rowsP. destruct (gW r);[|apply both in Rw;destruct Rw as (Rw & R2);apply both in Rw;destruct Rw as (R0 & R1);rewrite paid_eq in R1|apply both in Rw;destruct Rw as (R1 & R2);rewrite odd_eq in R1|apply both in Rw;destruct Rw as (R1 & R2);rewrite low_eq in R1| |apply both in Rw;destruct Rw as (R1 & R2);rewrite cut_e in R1].
 - rewrite <-level_eq. exact Rw.
 - rewrite <-rest_eq. apply Z.leb_le in R0. exact (conj R1 (conj R2 R0)).
 - rewrite <-rest_eq. exact (conj R1 R2).
 - rewrite <-rest_eq. exact (conj R1 R2).
 - rewrite <-lin3w54_wfast.levelE_eq. exact Rw.
 - rewrite <-restU_eq. exact (conj R1 R2).
Qed.
End Reg.
Definition kidStopM (k:nat) (s:stopKind) (Q:Z) : bool := if stopT k s Q &&& kidStopT k s Q then true else lin3xp0_reg.threeWideT k Q.
(* one stop, three kinds of root *)
Definition StopM n hh cb : Prop := let k:=level n in let q:=lastTurn k in
 (rootCase k (rootDate k) -> seedGap k -> KidStop n hh cb) /\ (rootDate k mod 2=1 -> capped k -> lin3x05_child.occGap k -> KidStopO n hh cb) /\ (rootFirst k (rootDate k) -> lin3xs9_kid.StopAny n hh cb).
Theorem stop_strip n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> lin3xp0_stop.threeWideP k -> StopM n (hhOf Three q) (cbOf Three (PK k)).
Proof.
 intros k q Ek K4 Pk Wd. assert (K:7<=k) by (clear -Ek;lia). pose proof (sizes_of n Three K) as Sz. split;[|split].
 - intros RC Sg. exact (conj Sz (lin3xt6_kid.kid_strip n z Ek K4 Pk Wd RC Sg)).
 - intros Od Ca Og. split;[exact Sz|]. destruct (lin3xt6_kid.kid_strip_occ n z Ek K4 Pk Wd Od Ca Og) as (Law & Stop). exact (ostop_of_mode n _ _ _ Law Stop).
 - intro Fi. split;[exact Sz|]. destruct (lin3xt6_kid.kid_strip_first n z Ek K4 Pk Wd Fi) as (Law & Stop). eexists. split;[exact Law|exact (lin3xs9_part.stop_of_T n _ _ _ Stop)].
Qed.
Theorem stop_any n0 z (r:RegLevel) : let n:=S n0 in let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> kidStopM k (gS r) (gQ r)=true ->
 Z.of_nat q=gQ r /\ ((64<=pK k)%Z -> rootDate k+4<=q -> 2*(8*k+64)<=rootDate k -> exists hh cb,StopM n hh cb).
Proof.
 intros n k q Kz K4 H. assert (K:7<=k) by (clear -Kz;lia). unfold kidStopM in H. destruct (stopT k (gS r) (gQ r) &&& kidStopT k (gS r) (gQ r)) eqn:E.
 - apply both in E. destruct E as (St & A). destruct (stop_ok k (gS r) (gQ r) K St) as (VQ & SP). split;[exact VQ|]. intros Pk Cq Big. exists (hhOf (gS r) q),(cbOf (gS r) (PK k)). split;[|split].
   + intros RC Sg. exact (kid_free_stop n0 z r Kz K4 Pk SP VQ A Cq Big RC Sg).
   + intros Od Ca Og. exact (kid_occ_stop n0 z r Kz K4 Pk SP VQ A Cq Big Od Ca Og).
   + intro Fi. refine (lin3xs9_kid.stop_first n z (gS r) (gQ r) Kz K4 Pk _ SP VQ _ Cq Big Fi).
     * unfold kidStopT in A. destruct (gS r);try discriminate A;reflexivity.
     * intro Es. rewrite Es in A. unfold kidStopT in A. destruct (liftT k (gQ r)) eqn:E2;[left;exact E2|right;exact A].
 - destruct (lin3xp0_reg.three_wide_ok k (gQ r) K H) as (VQ & Wd). split;[exact VQ|]. intros Pk _ _. exists (hhOf Three q),(cbOf Three (PK k)). exact (stop_strip n z Kz K4 Pk Wd).
Qed.
Definition firstPart (r:RegLevel) : bool := isFirst (gR r) &&& lin3xs9_reg.rowG r &&& lin3xs9_reg.lowG r.
(* occupied root (Low, Mid or High) at C = 3 mod 4 over a paid row two: no test on row two's marker 0 (lin3xt1_two.child_second_total: saved or gone is total) *)
Definition occ3Part (k:nat) (r:RegLevel) : bool := (gC r mod 4=?3)%Z &&& (match gR r with Low|Mid|High => true | _ => false end) &&& (match gW r with Paid => true | _ => false end) &&& ogapT k (gC r).
(* THE CHILD PRODUCT: any stop x (First root without the gap test | free root | occupied root) x rows *)
Definition kidProdM (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 Nat.eqb (k mod 4) 0 &&& (gC r+4<=?gQ r)%Z &&& kidStopM k (gS r) (gQ r) &&& partsK n0 z r &&& childT k (row 2 r) (above z r) z &&&
 (if firstPart r then true else (row 0 r+4<=?callZ r)%Z &&& (if kidFree k r then true else if occ3Part k r then true else kidOcc k r)).
Theorem keep_kid n0 z r : kidProdT n0 z r=true -> kidProdM n0 z r=true.
Proof.
 intro H. unfold kidProdT in H. cbv zeta in H. do 6 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). destruct (common_parts n0 z r A2) as (St & Pt).
 unfold kidProdM,kidStopM. cbv zeta. rewrite H,A4,St,A0,Pt,A1,A3. destruct (firstPart r);[reflexivity|]. destruct (kidFree (level (S n0)) r);[reflexivity|]. destruct (occ3Part (level (S n0)) r);[reflexivity|exact A].
Qed.
Theorem keep_HG n0 z r : lin3xt1_kid.kidHG n0 z r=true -> kidProdM n0 z r=true.
Proof.
 intro H. unfold lin3xt1_kid.kidHG in H. cbv zeta in H. do 8 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). destruct (common_parts n0 z r A1) as (St & Pt).
 unfold lin3xh1_reg.isHigh in A6. destruct (gR r) eqn:Er;try discriminate A6. destruct (gW r) eqn:Ew;try discriminate A6.
 unfold kidProdM,kidStopM. cbv zeta. rewrite A5,A3,St,Pt,A0,A2.
 replace (kidStopT (level (S n0)) (gS r) (gQ r)) with true by (symmetry;unfold kidStopT;destruct (gS r);try discriminate H;reflexivity).
 destruct (firstPart r);[reflexivity|]. destruct (kidFree _ r);[reflexivity|]. unfold occ3Part. rewrite A4,Er,Ew,A. reflexivity.
Qed.
Theorem keep_first n0 z r : lin3xs9_reg.firstT n0 z r=true -> kidProdM n0 z r=true.
Proof.
 intro H. unfold lin3xs9_reg.firstT,lin3xs9_reg.firstG in H. cbv zeta in H. do 8 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). destruct (common_parts n0 z r A0) as (St & Pt).
 unfold kidProdM,kidStopM,firstPart. cbv zeta. rewrite H,A3,St,Pt,A,A6,A2,A1.
 replace (kidStopT (level (S n0)) (gS r) (gQ r)) with true;[reflexivity|]. symmetry. unfold lin3xs9_reg.markT in A4. unfold kidStopT. destruct (gS r);try discriminate A5;first [reflexivity|exact A4].
Qed.
Local Notation Std n z := (lin3e786_switch.secondToll (level n)=true /\ lin3w07_pair.secondEnds0 n /\ 0<wideMarker (secondD (level n)) (initialUpper (level n)) (finalK (level n))).
Local Notation MG n := (21+botMg (vK (level n)))%Z.
Local Notation FR n := (botFront FE (vK (level n))).
Local Notation headZ n := (KidHead n lin3v23_rows.lowaS lin3v23_head.lowbZ (MG n) (FR n)).
Local Notation headS n := (KidHead n lin3v23_rows.lowaS lin3v23_rows.lowbS (MG n) (FR n)).
Local Notation headO n := (KidHeadO n lin3v23_rows.lowaS lin3v23_head.lowbZ (MG n) (FR n)).
Section Kid.
Variables (n0 z:nat) (r:RegLevel) (src:Q*tape).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation q := (lastTurn k).
Local Notation P := (upperP k).
(* free (with the seed gap) and occupied roots: the text of lin3xs4_kid.kid_prod_step *)
Theorem step_rest : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> k mod 4=0 -> Z.of_nat q=gQ r -> (exists hh cb,StopM n hh cb) -> partsK n0 z r=true -> childT k (row 2 r) (above z r) z=true ->
 (row 0 r+4<=?callZ r)%Z=true -> (gC r+4<=?gQ r)%Z=true -> (if kidFree k r then true else kidOcc k r)=true -> lineStep n z src.
Proof.
 intros Start Nx H VQ (h9 & c9 & SM) Pt A1 A3 A4 A. apply Z.leb_le in A3,A4.
 destruct (parts_ok n0 z r Pt VQ) as ((Kz & Z1 & Zb0) & (V & _ & Cq3 & Big) & Pk & RP & EX & EF & Rw & Fl).
 assert (K:7<=k) by (clear - Kz;lia). assert (Zc:(Z.of_nat z<=1000000)%Z) by (clear - Zb0;lia). assert (C12:12<=C) by (clear - Big;lia).
 assert (Cq4:C+4<=q) by (clear - V VQ A4;lia).
 assert (Paid:paidRow (gW r)=true -> Std n z /\ KidRows n z lin3v23_rows.lowaS lin3v23_rows.lowbS (MG n) (FR n) /\ KidRows n z lin3v23_rows.lowaS lin3v23_head.lowbZ (MG n) (FR n)).
 { intro Pw. destruct (rows_std n0 z r Kz K Zc EX EF A1 Fl Pw Rw A3) as (S2 & St & SE & Wm & EP & Rows).
   split;[exact (conj St (conj SE Wm))|]. split;(split;[exact EP|split;[exact S2|intros hh cb Sz;exact (Rows _ _ hh cb (proj2 (proj2 Sz)))]]). }
 destruct (kidFree k r) eqn:Fr.
 - unfold kidFree in Fr. apply both in Fr. destruct Fr as (Rt & Gp).
   assert (RC:rootCase k C).
   { unfold rootP in RP. cbv zeta in RP. destruct (gR r);try discriminate Rt;[left|left|right;left|right;right];first [exact RP|exact (proj2 RP)]. }
   assert (Sg:seedGap k).
   { destruct (isFirst (gR r)) eqn:If;[exact (gap_ok k (gC r) K Pk V Gp)|]. intro Fi. exfalso.
     unfold rootP in RP. cbv zeta in RP. destruct (gR r);try discriminate Rt;try discriminate If;[exact (proj1 RP Fi)|exact (proj1 (lin3v15_empty.empty_not_first k C K RP) Fi)]. }
   pose proof (proj1 SM RC Sg) as Stop.
   unfold rootP in RP. cbv zeta in RP. unfold rootX in Rt.
   destruct (paidRow (gW r)) eqn:Pw.
   + destruct (Paid eq_refl) as (Sd & RS & RZ).
     destruct (lin3ex4_kid.mod_all n0 r V) as [(M & Mz)|[(M & Mz)|[(M & Mz)|(M & Mz)]]];rewrite Mz in Rt;destruct (gR r);try discriminate Rt.
     all:first
     [ exact (product_kid n0 z _ _ _ _ _ _ src Kz H Z1 RC Stop (head_first01 n z Kz C12 Cq4 RP (or_introl M) Sd) RZ Start Nx)
     | exact (product_kid n0 z _ _ _ _ _ _ src Kz H Z1 RC Stop (head_first01 n z Kz C12 Cq4 RP (or_intror M) Sd) RZ Start Nx)
     | exact (product_kid n0 z _ _ _ _ _ _ src Kz H Z1 RC Stop (head_first23 n z Kz C12 Cq4 RP (or_introl M) Sd) RS Start Nx)
     | exact (product_kid n0 z _ _ _ _ _ _ src Kz H Z1 RC Stop (head_first23 n z Kz C12 Cq4 RP (or_intror M) Sd) RS Start Nx)
     | exact (product_kid n0 z _ _ _ _ _ _ src Kz H Z1 RC Stop (head_empty0 n z Kz C12 Cq4 RP M Sd) RZ Start Nx)
     | exact (product_kid n0 z _ _ _ _ _ _ src Kz H Z1 RC Stop (head_empty2 n z Kz C12 Cq4 RP M Sd) RZ Start Nx)
     | exact (product_kid n0 z _ _ _ _ _ _ src Kz H Z1 RC Stop (head_extra1 n z Kz C12 Cq4 (proj1 RP) (proj2 RP) M Sd) RZ Start Nx)
     | exact (product_kid n0 z _ _ _ _ _ _ src Kz H Z1 RC Stop (head_extra3 n z Kz C12 Cq4 (proj1 RP) (proj2 RP) M Sd) RS Start Nx) ].
   + assert (Lw:gW r=Low2 /\ isFirst (gR r)=true /\ (2<=gC r mod 4)%Z).
     { destruct (gR r);try discriminate Rt;destruct (gW r);try discriminate Rt;(split;[reflexivity|split;[reflexivity|apply Z.leb_le;exact Rt]]). }
     destruct Lw as (Lw & If & C2).
     assert (Fi:rootFirst k C) by (destruct (gR r);try discriminate If;exact RP).
     destruct (rows_low n0 z r Kz K Zc EX EF A1 Fl Lw Rw) as (S2 & Ld & EP & Rows).
     assert (M:C mod 4=2 \/ C mod 4=3) by (destruct (lin3ex4_kid.mod_all n0 r V) as [(M & Mz)|[(M & Mz)|[(M & Mz)|(M & Mz)]]];[exfalso;clear -Mz C2;lia|exfalso;clear -Mz C2;lia|left;exact M|right;exact M]).
     refine (product_kid n0 z _ _ _ _ _ _ src Kz H Z1 RC Stop (head_first23_low n z Kz C12 Cq4 Fi M Ld) _ Start Nx).
     split;[exact EP|]. split;[exact S2|]. intros hh cb Sz. exact (Rows _ _ hh cb (proj2 (proj2 Sz))).
 - unfold kidOcc in A. do 3 (apply both in A;let B:=fresh "B" in destruct A as (A & B)).
   destruct (Paid B1) as (Sd & _ & RZ).
   pose proof (ogap_ok k (gC r) K Pk V B0) as Og.
   unfold rootP in RP. cbv zeta in RP. unfold occRootK in A.
   assert (Occ:(C mod 4=1 \/ C mod 4=3 /\ (gC r mod 4=3)%Z) /\ capped k /\ contact4 k /\ lin3w43_face.enterOcc n).
   { destruct (lin3ex4_kid.mod_all n0 r V) as [(M & Mz)|[(M & Mz)|[(M & Mz)|(M & Mz)]]];rewrite Mz in A;destruct (gR r);try discriminate A.
     - destruct (lin3x05_case.case_one k K M RP) as (OC & Cc). split;[left;exact M|]. split;[exact (lin3x05_guard.case_cap k K OC)|]. split;[exact Cc|exact (enter_case n K OC)].
     - assert (Bw:lin3xh1_contact.highW k).
       { destruct RP as [Lo Hi]. split;[exact Lo|]. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (lin3e41_tow.dP (lin3e257_measured.lowD k 3))) ltac:(clear;lia) ltac:(clear;lia)) as Pw. cbv zeta. clear - Hi Pw. lia. }
       destruct (lin3xh1_root.facts_w k K M Bw) as (Pr & XA & _). split;[left;exact M|]. split;[exact XA|]. split;[exact (lin3xj5_kid.high_four k RP)|exact (lin3w43_face.enter_high n K M Pr)].
     - destruct (lin3x05_case.case_three_low k K M RP (proj1 Sd)) as (OC & Cc). split;[right;exact (conj M Mz)|]. split;[exact (lin3x05_guard.case_cap k K OC)|]. split;[exact Cc|exact (enter_case n K OC)].
     - destruct (lin3x05_case.case_three_middle k K M RP (proj1 Sd)) as (OC & Cc). split;[right;exact (conj M Mz)|]. split;[exact (lin3x05_guard.case_cap k K OC)|]. split;[exact Cc|exact (enter_case n K OC)]. }
   destruct Occ as (Md & Ca & Cc & En).
   assert (Odd:C mod 2=1).
   { clear -Md. pose proof (Nat.div_mod_eq C 4). pose proof (Nat.div_mod_eq C 2). pose proof (Nat.mod_upper_bound C 2 ltac:(lia)). lia. }
   pose proof (proj1 (proj2 SM) Odd Ca Og) as Stop.
   refine (product_kid_occ n0 z _ _ _ _ _ _ src Kz H Z1 En Stop _ RZ Start Nx).
   destruct Md as [M|(M & Mz)];[exact (head_occ1 n z Kz C12 Cq4 M Cc Sd)|].
   rewrite Mz in B. change (3=?3)%Z with true in B. cbv iota in B. rewrite cut_e in B.
   assert (V2:Z.of_nat (horizonX k)=row 0 r).
   { unfold rowsP in Rw. destruct (gW r);try discriminate B1;[exact (proj1 (lin3w48_c_w12_level.row2 k z _ _ _ _ _ _ K Kz EX EF Rw))|exact (proj1 (lin3w48_c_w37_level.second_only n _ _ _ K EX EF (proj1 Rw) A3))]. }
   exact (head_occ3 n z Kz C12 Cq4 M Cc (proj1 Sd) (ends_X n _ _ _ K C12 M EX EF V2 (proj1 (proj2 Sd)) B)).
Qed.
(* First root, the seed gap not asked: the text of lin3xs9_kid.first_step_any *)
Theorem step_first : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 k mod 4=0 -> Z.of_nat q=gQ r -> (exists hh cb,StopM n hh cb) -> isFirst (gR r)=true ->
 (gC r+4<=gQ r)%Z -> (gW r=Tight \/ (row 0 r+4<=callZ r)%Z) -> (gW r=Low2 -> (2<=gC r mod 4)%Z) ->
 match gW r with Paid|Odd3|Tight|Low2 => True | _ => False end ->
 partsK n0 z r=true -> childT k (row 2 r) (above z r) z=true -> lineStep n z src.
Proof.
 intros Start Nx K4 VQ (h9 & c9 & SM) If Cz Dn L2 Wk0 Cm Ct.
 destruct (parts_ok n0 z r Cm VQ) as ((Kz & Z1 & Zb0) & (V & _ & Cq3 & Big) & Pk & RP & EX & EF & Rw & Fl).
 assert (K:7<=k) by (clear - Kz;lia). assert (Zc:(Z.of_nat z<=1000000)%Z) by (clear - Zb0;lia). assert (C12:12<=C) by (clear - Big;lia).
 assert (Cq4:C+4<=q) by (clear - V VQ Cz;lia).
 assert (Fi:rootFirst k C) by (unfold rootP in RP;cbv zeta in RP;destruct (gR r);try discriminate If;exact RP).
 pose proof (proj2 (proj2 SM) Fi) as Stop.
 pose proof (lin3ex4_kid.mod_all n0 r V) as Md.
 destruct (gW r) eqn:Ew;try (exfalso;exact Wk0).
 all: cycle -1.
 all: try (assert (Pw:lin3ex4_kid.paidRow (gW r)=true) by (rewrite Ew;reflexivity);
  destruct (lin3ex4_kid.rows_std n0 z r Kz K Zc EX EF Ct Fl Pw Rw ltac:(destruct Dn as [X|X];[discriminate X|exact X])) as (S2 & St & SE & Wm & EP & Rows);
  assert (RA:forall la lb,lin3xs9_kid.RowsAny n z la lb (MG n) (FR n)) by (intros la lb;split;[exact EP|split;[exact S2|intros hh cb Sz;exact (Rows la lb hh cb (proj2 (proj2 Sz)))]]);
  destruct Md as [(M & _)|[(M & _)|[(M & _)|(M & _)]]];
  [exact (lin3xs9_kid.product_any n0 z _ _ _ _ _ _ src Kz K4 Z1 Fi Stop (lin3xs9_kid.root01 n z Kz C12 Cq4 Fi (or_introl M) St (or_introl SE)) (RA _ _) Start Nx)
  |exact (lin3xs9_kid.product_any n0 z _ _ _ _ _ _ src Kz K4 Z1 Fi Stop (lin3xs9_kid.root01 n z Kz C12 Cq4 Fi (or_intror (conj M Wm)) St (or_introl SE)) (RA _ _) Start Nx)
  |exact (lin3xs9_kid.product_any n0 z _ _ _ _ _ _ src Kz K4 Z1 Fi Stop (lin3xs9_kid.root23 n z Kz C12 Cq4 Fi (or_introl M) St (or_introl SE)) (RA _ _) Start Nx)
  |exact (lin3xs9_kid.product_any n0 z _ _ _ _ _ _ src Kz K4 Z1 Fi Stop (lin3xs9_kid.root23 n z Kz C12 Cq4 Fi (or_intror M) St (or_introl SE)) (RA _ _) Start Nx)]).
 all: try (destruct (lin3xs9_kid.rows_tight n0 z r Ew Kz Zc EX EF Ct Fl Rw) as (St & SE & RA); pose proof (lin3xs9_kid.tight_mark n K SE) as Wm;
  destruct Md as [(M & _)|[(M & _)|[(M & _)|(M & _)]]];
  [exact (lin3xs9_kid.product_any n0 z _ _ _ _ _ _ src Kz K4 Z1 Fi Stop (lin3xs9_kid.root01 n z Kz C12 Cq4 Fi (or_introl M) St (or_intror SE)) (RA _ _) Start Nx)
  |exact (lin3xs9_kid.product_any n0 z _ _ _ _ _ _ src Kz K4 Z1 Fi Stop (lin3xs9_kid.root01 n z Kz C12 Cq4 Fi (or_intror (conj M Wm)) St (or_intror SE)) (RA _ _) Start Nx)
  |exact (lin3xs9_kid.product_any n0 z _ _ _ _ _ _ src Kz K4 Z1 Fi Stop (lin3xs9_kid.root23 n z Kz C12 Cq4 Fi (or_introl M) St (or_intror SE)) (RA _ _) Start Nx)
  |exact (lin3xs9_kid.product_any n0 z _ _ _ _ _ _ src Kz K4 Z1 Fi Stop (lin3xs9_kid.root23 n z Kz C12 Cq4 Fi (or_intror M) St (or_intror SE)) (RA _ _) Start Nx)]).
 all: destruct (lin3ex4_kid.rows_low n0 z r Kz K Zc EX EF Ct Fl Ew Rw) as (S2 & Ld & EP & Rows); specialize (L2 eq_refl);
  assert (M:C mod 4=2 \/ C mod 4=3) by (destruct Md as [(M & Mz)|[(M & Mz)|[(M & Mz)|(M & Mz)]]];[exfalso;clear -Mz L2;lia|exfalso;clear -Mz L2;lia|left;exact M|right;exact M]);
  exact (lin3xs9_kid.product_any n0 z _ _ _ _ _ _ src Kz K4 Z1 Fi Stop (lin3xs9_kid.root23_low n z Kz C12 Cq4 Fi M Ld) (conj EP (conj S2 (fun hh cb Sz=>Rows _ _ hh cb (proj2 (proj2 Sz))))) Start Nx).
Qed.
Theorem step_occ3 : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> k mod 4=0 -> Z.of_nat q=gQ r -> (exists hh cb,StopM n hh cb) -> partsK n0 z r=true -> childT k (row 2 r) (above z r) z=true ->
 (row 0 r+4<=?callZ r)%Z=true -> (gC r+4<=?gQ r)%Z=true -> occ3Part k r=true -> lineStep n z src.
Proof.
 intros Start Nx H VQ (h9 & c9 & SM) Pt Ct Dn Cz O. pose proof Dn as Dn'. apply Z.leb_le in Dn,Cz.
 destruct (parts_ok n0 z r Pt VQ) as ((Kz & Z1 & Zb0) & (V & _ & Cq3 & Big) & Pk & RP & EX & EF & Rw & Fl).
 assert (K:7<=k) by (clear - Kz;lia). assert (Zc:(Z.of_nat z<=1000000)%Z) by (clear - Zb0;lia). assert (C12:12<=C) by (clear - Big;lia). assert (Cq4:C+4<=q) by (clear - V VQ Cz;lia).
 unfold occ3Part in O. do 3 (apply both in O;let B:=fresh "B" in destruct O as (O & B)). pose proof (mod_date _ r 3 V O) as M.
 pose proof (ogap_ok k (gC r) K Pk V B) as Og.
 assert (Ew:gW r=Paid) by (destruct (gW r);try discriminate B0;reflexivity).
 destruct (rows_std n0 z r Kz K Zc EX EF Ct Fl ltac:(rewrite Ew;reflexivity) Rw Dn) as (S2 & St & SE & _ & EP & Rows).
 unfold rowsP in Rw. rewrite Ew in Rw. pose proof (lin3w23_marker.last_marker k K Pk) as Mq.
 assert (OR:lin3x05_cross.occRoot k).
 { unfold rootP in RP. cbv zeta in RP. destruct (gR r);try discriminate B1.
   - exact (lin3x05_shape.occ_root_low n z Kz M RP St Mq). - exact (lin3x05_shape.occ_root_middle n z Kz M RP St Mq). - exact (lin3xo5_root.occ_root_high n z Kz M RP St Mq). }
 destruct OR as (OC & X4 & _).
 assert (Odd:C mod 2=1) by (clear -M;pose proof (Nat.div_mod_eq C 4);pose proof (Nat.div_mod_eq C 2);pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia).
 pose proof (proj1 (proj2 SM) Odd (lin3x05_guard.case_cap k K OC) Og) as Stop.
 pose proof (lin3xt1_two.child_second_total n z _ _ _ _ _ _ Kz M ltac:(clear - Big;lia) EX EF Rw X4 SE) as Sec.
 refine (product_kid_occ n0 z _ _ _ _ _ _ src Kz H Z1 (enter_case n K OC) Stop _ (conj EP (conj S2 (fun hh cb Sz=>Rows _ _ hh cb (proj2 (proj2 Sz))))) Start Nx).
 intros TD hh cb (C0 & _) St9. exists (6*P+18). split;[exact (le_n _)|]. exact (lin3xu1_gone.head_gone3X n z TD hh cb Kz C0 St9 M C12 X4 Cq4 St Sec).
Qed.
Theorem kid_step_M : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> kidProdM n0 z r=true -> lineStep n z src.
Proof.
 intros Start Nx H. unfold kidProdM in H. cbv zeta in H. do 5 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). apply Nat.eqb_eq in H. apply Z.leb_le in A3.
 assert (Kz:k=z+7) by (pose proof A1 as X1;unfold partsK in X1;do 2 (apply both in X1;destruct X1 as (X1 & _));unfold sizeT in X1;do 7 (apply both in X1;destruct X1 as (X1 & _));exact (proj1 (Nat.eqb_eq _ _) X1)).
 destruct (stop_any n0 z r Kz H A2) as (VQ & Stp).
 pose proof (parts_ok n0 z r A1 VQ) as ((_ & _ & _) & (V & _ & _ & Big) & Pk & _).
 pose proof (Stp Pk ltac:(clear - V VQ A3;lia) Big) as SM.
 destruct (firstPart r) eqn:Fp.
 - unfold firstPart in Fp. apply both in Fp. destruct Fp as (Fp & Lo). apply both in Fp. destruct Fp as (Fi & Rg). unfold lin3xs9_reg.rowG in Rg. unfold lin3xs9_reg.lowG in Lo.
   refine (step_first Start Nx H VQ SM Fi A3 _ _ _ A1 A0).
   + destruct (gW r);try discriminate Rg;try (right;apply Z.leb_le;first [exact Rg|exact Lo]). left. reflexivity.
   + intro E. rewrite E in Rg. apply Z.leb_le. exact Rg.
   + destruct (gW r);try discriminate Rg;exact I.
 - apply both in A. destruct A as (Dn & A). apply Z.leb_le in A3. destruct (occ3Part k r) eqn:O3;[exact (step_occ3 Start Nx H VQ SM A1 A0 Dn A3 O3)|exact (step_rest Start Nx H VQ SM A1 A0 Dn A3 A)].
Qed.
End Kid.
