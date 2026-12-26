From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xu9_two lin3b2_rle lin3e223_place lin3e257_measured lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e695_law lin3e696_last lin3e696_law lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e83_law lin3e9_unit lin3ex4_head lin3ex4_kid lin3ex4_ohead lin3ex4_ostop lin3ex4_wide lin3f01_site lin3f03_guard lin3f18_sweep lin3f27_link lin3i22_rear lin3r_rules lin3v05_end lin3v15_empty lin3v18_second lin3v19_floor lin3v19_hbot lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows lin3v23_unpaid lin3w07_pair lin3w23_marker lin3w37_chain lin3w37_stop lin3w41_band lin3w41_head lin3w43_face lin3w48_c_w12_level lin3w48_c_w14_facts lin3w48_c_w37_level lin3w48_c_w41_level lin3w48_fast lin3w56_head lin3x04_dec lin3x04_heads lin3x04_stop lin3x05_case lin3x05_child lin3x05_guard lin3x05_law lin3x05_site lin3x32_frame lin3x52_root lin3x92_level lin3xe9_child lin3xe9_kid lin3xh1_contact lin3xh1_root lin3xj5_kid lin3xk0_kid lin3xs4_kstep lin3xs4_ostop lin3xs4_two lin3y03_kid lin3y03_num.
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
From L3 Require Import lin3xs4_kid lin3xu9_test.
(* lin3xu9_wkid: ONE THIN BRANCH for the child: lin3xs4_kid.kidProdT with its stop test replaced by lin3xu9_test.dropK (the stop label of the table is not read); roots, second row and rows are lin3xs4_kid's parts unchanged.
   partsW = lin3y03_level.commonT without its stop test.  Built on finished stages only.  dropOver old: the same in front of any child checker with its soundness.
   In the product form this is one more STOP instance (drop_free, drop_occ, drop_first of lin3xu9_test).  Not a statement that the machine never halts. *)
Local Notation contact4 k := (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z.
Local Notation capped k := (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z.
Local Notation Std n z := (lin3e786_switch.secondToll (level n)=true /\ lin3w07_pair.secondEnds0 n /\ 0<wideMarker (secondD (level n)) (initialUpper (level n)) (finalK (level n))).
Local Notation MG n := (21+botMg (vK (level n)))%Z.
Local Notation FR n := (botFront FE (vK (level n))).
Local Notation headZ n := (KidHead n lin3v23_rows.lowaS lin3v23_head.lowbZ (MG n) (FR n)).
Local Notation headS n := (KidHead n lin3v23_rows.lowaS lin3v23_rows.lowbS (MG n) (FR n)).
Local Notation headO n := (KidHeadO n lin3v23_rows.lowaS lin3v23_head.lowbZ (MG n) (FR n)).
Section Parts.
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

Definition partsW : bool := sizeT k z r &&& rootT k (gR r) (gC r) &&& rowsT k z r.
Lemma partsW_ok : partsW=true -> Z.of_nat q=gQ r ->
 (k=z+7 /\ 1<=z /\ (Z.of_nat z+16<=1000000)%Z) /\ (Z.of_nat C=gC r /\ Z.of_nat q=gQ r /\ C+3<=q /\ 2*(8*k+64)<=C) /\ (64<=pK k)%Z /\ rootP k (gR r) /\
 pK k=X /\ Z.of_nat (finalK k)=F /\ (rowsP n0 z r) /\ lin3w48_c_w12_level.fronts U4 us z=F1.
Proof.
 intros H VQ. unfold partsW in H. apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (Sz & Ro).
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
End Parts.
Definition dropKidT (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 Nat.eqb (k mod 4) 0 &&& (gC r+4<=?gQ r)%Z &&& (row 0 r+4<=?callZ r)%Z &&& partsW n0 z r &&& childT k (row 2 r) (above z r) z &&& dropK k (gQ r) &&&
 (if kidFree k r then true else kidOcc k r).
Section Step.
Variables (n0 z:nat) (r:RegLevel) (src:Q*tape).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation q := (lastTurn k).
Local Notation P := (upperP k).
Theorem drop_kid_step : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> dropKidT n0 z r=true -> lineStep n z src.
Proof.
 intros Start Nx H. unfold dropKidT in H. cbv zeta in H.
 do 6 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). apply Nat.eqb_eq in H. apply Z.leb_le in A3,A4.
 assert (Kz:k=z+7) by (pose proof A2 as X1;unfold partsW in X1;do 2 (apply both in X1;destruct X1 as (X1 & _));unfold sizeT in X1;do 7 (apply both in X1;destruct X1 as (X1 & _));exact (proj1 (Nat.eqb_eq _ _) X1)).
 destruct (drop_ok k _ ltac:(clear - Kz;lia) A0) as (VQ & Bd).
 destruct (partsW_ok n0 z r A2 VQ) as ((_ & Z1 & Zb0) & (V & _ & Cq3 & Big) & Pk & RP & EX & EF & Rw & Fl).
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
   pose proof (drop_free n z Kz H Pk Bd RC Sg) as Stop.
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
   pose proof (drop_occ n z Kz H Pk Bd Odd Ca Og) as Stop.
   refine (product_kid_occ n0 z _ _ _ _ _ _ src Kz H Z1 En Stop _ RZ Start Nx).
   destruct Md as [M|(M & Mz)];[exact (head_occ1 n z Kz C12 Cq4 M Cc Sd)|].
   rewrite Mz in B. change (3=?3)%Z with true in B. cbv iota in B. rewrite cut_e in B.
   assert (V2:Z.of_nat (horizonX k)=row 0 r).
   { unfold rowsP in Rw. destruct (gW r);try discriminate B1;[exact (proj1 (lin3w48_c_w12_level.row2 k z _ _ _ _ _ _ K Kz EX EF Rw))|exact (proj1 (lin3w48_c_w37_level.second_only n _ _ _ K EX EF (proj1 Rw) A3))]. }
   exact (head_occ3 n z Kz C12 Cq4 M Cc (proj1 Sd) (ends_X n _ _ _ K C12 M EX EF V2 (proj1 (proj2 Sd)) B)).
Qed.
End Step.
Definition dropOver (old:nat->nat->RegLevel->bool) n0 z r : bool := if dropKidT n0 z r then true else old n0 z r.
Theorem drop_over_step (old:nat->nat->RegLevel->bool) :
 (forall n0 z r (src:Q*tape),c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> old n0 z r=true -> lineStep (S n0) z src) ->
 forall n0 z r (src:Q*tape),c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> dropOver old n0 z r=true -> lineStep (S n0) z src.
Proof. intros O n0 z r src Start Nx H. unfold dropOver in H. destruct (dropKidT n0 z r) eqn:E;[exact (drop_kid_step n0 z r src Start Nx E)|exact (O n0 z r src Start Nx H)]. Qed.
Theorem keep_drop_over (old:nat->nat->RegLevel->bool) n0 z r : old n0 z r=true -> dropOver old n0 z r=true.
Proof. intro H. unfold dropOver. rewrite H. destruct (dropKidT n0 z r);reflexivity. Qed.
