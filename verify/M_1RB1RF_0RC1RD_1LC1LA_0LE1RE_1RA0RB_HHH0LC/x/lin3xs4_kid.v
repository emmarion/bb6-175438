From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e223_place lin3e257_measured lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e695_law lin3e696_last lin3e696_law lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e83_law lin3e9_unit lin3ex4_head lin3ex4_kid lin3ex4_ohead lin3ex4_ostop lin3ex4_wide lin3f01_site lin3f03_guard lin3f18_sweep lin3f27_link lin3i22_rear lin3r_rules lin3v05_end lin3v15_empty lin3v18_second lin3v19_floor lin3v19_hbot lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows lin3v23_unpaid lin3w07_pair lin3w23_marker lin3w37_chain lin3w37_stop lin3w41_band lin3w41_head lin3w43_face lin3w48_c_w12_level lin3w48_c_w14_facts lin3w48_c_w37_level lin3w48_c_w41_level lin3w48_fast lin3w56_head lin3x04_dec lin3x04_heads lin3x04_stop lin3x05_case lin3x05_child lin3x05_guard lin3x05_law lin3x05_site lin3x32_frame lin3x52_root lin3x92_level lin3xe9_child lin3xe9_kid lin3xh1_contact lin3xh1_root lin3xj5_kid lin3xk0_kid lin3xs4_kstep lin3xs4_ostop lin3xs4_two lin3y03_kid lin3y03_num.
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
(* lin3xs4_kid (work/lin3xs4/gen_kid2.py): THE CHILD LEVEL (0 mod 4) AS A PRODUCT.  Interface between the parts: the size pair (hh,cb) of the stop, the drop rc of the root, the margin / front (mg,fr) behind row two and the two lower bounds la, lb.
   KidStop / KidStopO : the stop (free root / occupied root) reaches its exit;  KidHead / KidHeadO : root and row two walk from ANY stop's exit;  KidRows : the rows from three up.
   Nothing here says that the machine never halts. *)
Local Notation childHeadX := lin3w37_chain.childHeadX.
Local Notation childRowsW := lin3w37_chain.childRowsW.
Local Notation contact4 k := (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z.
Local Notation capped k := (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z.
Definition sizes n hh cb : Prop := 33<=cb<=4*PK (level n)+9 /\ 8*lastTurn (level n)+36<=2*hh<=8*lastTurn (level n)+42.
Definition KidStop n hh cb : Prop := sizes n hh cb /\ exists TD:tailRel,lin3w37_stop.siteLawX n TD /\ lin3w37_stop.childStopX n TD hh cb.
Definition KidStopO n hh cb : Prop := sizes n hh cb /\ exists TD:tailRel,lin3ex4_ostop.siteLawOX n TD /\ lin3ex4_ostop.childStopOX n TD hh cb.
Definition KidHead n la lb mg fr : Prop := forall (TD:tailRel) hh cb,sizes n hh cb -> lin3w37_stop.childStopX n TD hh cb ->
 exists rc,rc<=3*upperP (level n)+9 /\ childHeadX la lb n TD hh rc cb mg fr.
Definition KidHeadO n la lb mg fr : Prop := forall (TD:tailRel) hh cb,sizes n hh cb -> lin3ex4_ostop.childStopOX n TD hh cb ->
 exists rc,rc<=6*upperP (level n)+18 /\ childHeadX la lb n TD hh rc cb mg fr.
Definition KidRows n z la lb mg fr : Prop := entryPrices (level n) z /\ lin3e786_test.secondOK (level n)=true /\
 forall hh cb,sizes n hh cb -> exists fo ws yhi,childRowsW la lb n z hh cb mg fr fo yhi ws.
Definition lineStep n z (src:Q*tape) : Prop := exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry n z dst.
Theorem product_kid n0 z hh cb la lb mg fr (src:Q*tape) : let n:=S n0 in let k:=level n in
 k=z+7 -> k mod 4=0 -> 1<=z -> rootCase k (rootDate k) -> KidStop n hh cb -> KidHead n la lb mg fr -> KidRows n z la lb mg fr ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> lineStep n z src.
Proof.
 intros n k Kz K4 Z1 RC (Sz & TD & Law & Stop) Head (EP & S2 & Rows) Start Nx.
 destruct (Head TD hh cb Sz Stop) as (rc & Rc & H). destruct (Rows hh cb Sz) as (fo & ws & yhi & Rw).
 destruct (lin3w37_chain.child_step_sizedX _ _ n0 z TD hh rc cb _ _ fo ws yhi src Kz K4 Z1 (proj2 (proj1 Sz)) Rc (proj2 Sz) EP S2 RC Law H Rw Start Nx) as (d & R & O & Hd).
 exists d. split;[exact R|]. unfold lin3x32_frame.lineEntry. do 5 eexists. split;[exact O|exact Hd].
Qed.
Theorem product_kid_occ n0 z hh cb la lb mg fr (src:Q*tape) : let n:=S n0 in let k:=level n in
 k=z+7 -> k mod 4=0 -> 1<=z -> lin3w43_face.enterOcc n -> KidStopO n hh cb -> KidHeadO n la lb mg fr -> KidRows n z la lb mg fr ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> lineStep n z src.
Proof.
 intros n k Kz K4 Z1 RC (Sz & TD & Law & Stop) Head (EP & S2 & Rows) Start Nx.
 destruct (Head TD hh cb Sz Stop) as (rc & Rc & H). destruct (Rows hh cb Sz) as (fo & ws & yhi & Rw).
 destruct (lin3xs4_kstep.child_step_sizedEX6 _ _ n0 z TD hh rc cb _ _ fo ws yhi src Kz K4 Z1 (proj2 (proj1 Sz)) Rc (proj2 Sz) EP S2 RC Law H Rw Start Nx) as (d & R & O & Hd).
 exists d. split;[exact R|]. unfold lin3x32_frame.lineEntry. do 5 eexists. split;[exact O|exact Hd].
Qed.
(* STOPS *)
Lemma sizes_of n s : 7<=level n -> sizes n (hhOf s (lastTurn (level n))) (cbOf s (PK (level n))).
Proof. exact (fun K=>size_ok (level n) s K). Qed.
Theorem stop_plain n z s : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> stopK s=true -> stopP k s -> (s=Lift -> 0<lastMark k (S q)) ->
 rootCase k (rootDate k) -> seedGap k -> KidStop n (hhOf s q) (cbOf s (PK k)).
Proof. intros k q Ek K4 Pk Sk SP Mk RC Sg. split;[exact (sizes_of n s ltac:(fold k;clear -Ek;lia))|exact (stopX n z s Ek K4 Pk Sk SP Mk RC Sg)]. Qed.
Theorem stop_leanX n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> stopP k ThreeLean ->
 rootCase k (rootDate k) -> seedGap k -> KidStop n (hhOf ThreeLean q) (cbOf ThreeLean (PK k)).
Proof. intros k q Ek K4 Pk SP RC Sg. split;[exact (sizes_of n _ ltac:(fold k;clear -Ek;lia))|exact (lin3xk0_kid.lean_X n z ThreeLean Ek K4 Pk eq_refl SP RC Sg)]. Qed.
Theorem stop_goneX n z Q : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> stopP k Lift -> Z.of_nat q=Q -> lin3x92_level.tollT k Q=true ->
 rootDate k+4<=q -> 2*(8*k+64)<=rootDate k -> rootCase k (rootDate k) -> seedGap k -> KidStop n (hhOf Lift q) (cbOf Lift (PK k)).
Proof.
 intros k q Ek K4 Pk SP VQ A Cq Big RC Sg. assert (K:7<=k) by (clear -Ek;lia). split;[exact (sizes_of n Lift K)|].
 cbn [stopP] in SP. cbv zeta in SP. destruct (lin3w48_c_w41_level.lift_sides n z Ek) as (Rm & U4).
 pose proof (lin3xe9_kid.toll_ok k Q K ltac:(clear - VQ Cq;lia) VQ A) as Tt. assert (Cl:rootDate k<q) by (clear - Cq;lia).
 exists (lin3w37_stop.wideTail n). split;[exact (lin3xe9_child.zero_child_site n z Ek K4 SP Rm Cl)|exact (lin3xe9_child.zero_child_stop n z Ek K4 Pk SP Tt Rm U4 Cl Big RC Sg)].
Qed.
Lemma ostop_of_mode n mode hh c0 : lin3x05_child.siteLawO n mode -> lin3x05_child.childStopO n mode hh c0 ->
 exists TD:tailRel,lin3ex4_ostop.siteLawOX n TD /\ lin3ex4_ostop.childStopOX n TD hh c0.
Proof.
 intros Law Stop. exists (fun U=>lin3f01_site.tailData n (lastTurn (level n)) (lin3x05_site.occRear (level n) U) mode). split.
 - exact Law.
 - unfold lin3ex4_ostop.childStopOX. cbv zeta. intros U h a t g R Fb Td Pay. unfold lin3x05_child.childStopO in Stop. cbv zeta in Stop.
   destruct (Stop U h a t g R Fb Td Pay) as (E & X). rewrite E in *. exact X.
Qed.
Theorem ostop_plain n z s : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> stopO s=true -> stopP k s ->
 rootDate k mod 2=1 -> capped k -> lin3x05_child.occGap k -> KidStopO n (hhOf s q) (cbOf s (PK k)).
Proof.
 intros k q Ek K4 Pk So SP Odd Ca Og. split;[exact (sizes_of n s ltac:(fold k;clear -Ek;lia))|].
 destruct (lin3xj5_kid.stop_high n z s Ek K4 Pk So SP Odd Ca Og) as (mode & Law & Stop). exact (ostop_of_mode n mode _ _ Law Stop).
Qed.
Theorem ostop_two n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> stopP k Two ->
 rootDate k mod 2=1 -> capped k -> lin3x05_child.occGap k -> KidStopO n (hhOf Two q) (cbOf Two (PK k)).
Proof.
 intros k q Ek K4 Pk SP Odd Ca Og. assert (K:7<=k) by (clear -Ek;lia). split;[exact (sizes_of n _ K)|]. cbn [stopP] in SP. cbv zeta in SP. destruct SP as (Cs & Ta).
 pose proof (lin3x04_stop.turns_any n z (19+4*q) Ek ltac:(clear;fold k q;lia)) as U19.
 exact (ostop_of_mode n _ _ _ (lin3x05_law.occ_law_guard n _ K K4 Cs (guard_of n _ K Cs Ta (lin3f03_guard.arith_four k q _ Ta)))
  (lin3xs4_two.occ_stop_two n K K4 Cs Ta U19 (lin3w23_marker.last_marker k K Pk) Odd Ca Og)).
Qed.
Theorem ostop_lean n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> stopP k ThreeLean ->
 rootDate k mod 2=1 -> capped k -> lin3x05_child.occGap k -> KidStopO n (hhOf ThreeLean q) (cbOf ThreeLean (PK k)).
Proof.
 intros k q Ek K4 Pk SP Odd Ca Og. split;[exact (sizes_of n _ ltac:(fold k;clear -Ek;lia))|].
 destruct (lin3xk0_kid.lean_occ n z ThreeLean Ek K4 Pk eq_refl SP Odd Ca Og) as (mode & Law & Stop). exact (ostop_of_mode n mode _ _ Law Stop).
Qed.
Theorem ostop_lift n z s : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> lin3ex4_wide.stopW s=true -> stopP k s -> (s=Lift -> 0<lastMark k (S q)) ->
 rootDate k<q -> rootDate k mod 2=1 -> capped k -> lin3x05_child.occGap k -> KidStopO n (hhOf s q) (cbOf s (PK k)).
Proof.
 intros k q Ek K4 Pk So SP Mk Cq Odd Ca Og. assert (K:7<=k) by (clear -Ek;lia). split;[exact (sizes_of n s K)|].
 pose proof (lin3w23_marker.last_marker k K Pk) as Lm.
 assert (Lf:lin3w41_band.liftFour k q /\ 0<lastMark k (S q)).
 { destruct s;try discriminate So;cbn [stopP] in SP;cbv zeta in SP.
   - split;[exact (lin3w41_band.lift_wide k q SP)|exact (proj2 (proj2 (lin3w48_c_w37_level.wide_sides n z Ek Pk SP)))].
   - split;[exact SP|exact (Mk eq_refl)]. }
 destruct Lf as (Lf & Mq). destruct (lin3w48_c_w41_level.lift_sides n z Ek) as (Rm & U4).
 exists (lin3ex4_ostop.occTail n). split;[exact (lin3xs4_ostop.cap_lift_law n z Ek K4 Lf Rm Cq)|].
 destruct s;try discriminate So;exact (lin3xs4_ostop.cap_lift_stop n z Ek K4 Lf Rm U4 Mq Lm Odd Ca Og).
Qed.
Theorem ostop_gone n z Q : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> stopP k Lift -> Z.of_nat q=Q -> lin3x92_level.tollT k Q=true ->
 rootDate k+4<=q -> 2*(8*k+64)<=rootDate k -> rootDate k mod 2=1 -> capped k -> lin3x05_child.occGap k -> KidStopO n (hhOf Lift q) (cbOf Lift (PK k)).
Proof.
 intros k q Ek K4 Pk SP VQ A Cq Big Odd Ca Og. assert (K:7<=k) by (clear -Ek;lia). split;[exact (sizes_of n Lift K)|].
 pose proof (lin3w23_marker.last_marker k K Pk) as Lm.
 cbn [stopP] in SP. cbv zeta in SP. destruct (lin3w48_c_w41_level.lift_sides n z Ek) as (Rm & U4).
 pose proof (lin3xe9_kid.toll_ok k Q K ltac:(clear - VQ Cq;lia) VQ A) as Tt. assert (Cl:rootDate k<q) by (clear - Cq;lia).
 exists (lin3ex4_ostop.occTail n). split;[exact (lin3xs4_ostop.cap_lift_law n z Ek K4 SP Rm Cl)|exact (lin3xs4_ostop.cap_gone_stop n z Ek K4 Pk SP Tt Rm U4 Cl Big Lm Odd Ca Og)].
Qed.
(* ROOT AND ROW TWO, for any stop *)
Local Notation Std n z := (lin3e786_switch.secondToll (level n)=true /\ lin3w07_pair.secondEnds0 n /\ 0<wideMarker (secondD (level n)) (initialUpper (level n)) (finalK (level n))).
Local Notation MG n := (21+botMg (vK (level n)))%Z.
Local Notation FR n := (botFront FE (vK (level n))).
Local Notation headZ n := (KidHead n lin3v23_rows.lowaS lin3v23_head.lowbZ (MG n) (FR n)).
Local Notation headS n := (KidHead n lin3v23_rows.lowaS lin3v23_rows.lowbS (MG n) (FR n)).
Local Notation headO n := (KidHeadO n lin3v23_rows.lowaS lin3v23_head.lowbZ (MG n) (FR n)).
Section Heads.
Variables (n z:nat).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Hypothesis Kz : k=z+7.
Hypothesis C12 : 12<=C.
Hypothesis Cq4 : C+4<=q.
Lemma K7n : 7<=k. Proof. clear -Kz. lia. Qed.
Theorem head_first01 : rootFirst k C -> C mod 4=0 \/ C mod 4=1 -> Std n z -> headZ n.
Proof.
 intros Fi M (St & SE & Wm) TD hh cb (C0 & _) Stop. exists (3*P+9). split;[exact (le_n _)|]. assert (Cq3:C+3<=q) by (clear -Cq4;lia).
 destruct M as [M|M];[exact (lin3ex4_head.head_lowX n z TD hh cb FE Kz C0 Stop Fi C12 Cq3 (or_introl (conj M eq_refl)) St SE)
  |exact (lin3ex4_head.head_lowX n z TD hh cb lin3f27_link.FV Kz C0 Stop Fi C12 Cq3 (or_intror (conj M (conj eq_refl Wm))) St SE)].
Qed.
Lemma rootH_of cb : 33<=cb -> rootFirst k C -> C mod 4=2 \/ C mod 4=3 -> exists rc,rc<=3*P+9 /\ lin3v19_hbot.childRootH n rc cb.
Proof.
 intros C0 Fi M. assert (X:exists rc,lin3v19_hbot.childRootH n rc cb).
 { destruct M as [M|M];eexists;[exact (lin3v19_hbot.child_root_twoH n cb K7n Fi C12 M)|exact (lin3v19_hbot.child_root_threeH n cb K7n ltac:(clear -C0;lia) Fi C12 M ltac:(clear -Cq4;lia))]. }
 destruct X as (rc & X). exists rc. split;[|exact X]. pose proof (proj2 (proj1 (proj2 X))) as Rc. cbv zeta in Rc. change (rc<=3*P+7) in Rc. clear -Rc. lia.
Qed.
Theorem head_first23 : rootFirst k C -> C mod 4=2 \/ C mod 4=3 -> Std n z -> headS n.
Proof.
 intros Fi M (St & SE & _) TD hh cb (C0 & _) Stop. destruct (rootH_of cb (proj1 C0) Fi M) as (rc & Rc & Root). exists rc. split;[exact Rc|].
 exact (lin3w37_chain.head_stdX n TD hh rc cb _ _ K7n C0 Stop Root St (lin3w07_pair.child_second_any n z Kz SE)).
Qed.
Theorem head_first23_low : rootFirst k C -> C mod 4=2 \/ C mod 4=3 -> lin3x04_dec.lowDec k ->
 KidHead n lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU (21+botMg (lin3v18_second.spentFields k))%Z F1.
Proof.
 intros Fi M Ld TD hh cb (C0 & _) Stop. destruct (rootH_of cb (proj1 C0) Fi M) as (rc & Rc & Root). exists rc. split;[exact Rc|].
 destruct (lin3x04_dec.low_guard_dec n z Kz Ld) as (G & Fr). destruct Ld as (X4 & Toll & T4 & _).
 assert (Ev:horizonX k mod 2=0).
 { pose proof (Nat.div_mod (horizonX k) 4 ltac:(clear;lia)). pose proof (Nat.div_mod (horizonX k) 2 ltac:(clear;lia)). pose proof (Nat.mod_upper_bound (horizonX k) 2 ltac:(clear;lia)). clear G Fr Stop. lia. }
 assert (Xm:horizonX k<finalK k) by (clear -T4;lia).
 pose proof (lin3ex4_head.head_unpaidX n TD hh rc cb _ _ K7n C0 Stop Root Toll Ev Xm G (le_n _) (le_n _)) as Head. cbv zeta in Head. rewrite Fr in Head. exact Head.
Qed.
Theorem head_empty0 : lin3e670_initial.rootEmpty k C -> C mod 4=0 -> Std n z -> headZ n.
Proof.
 intros RP M (St & SE & Wm) TD hh cb (C0 & _) Stop. exists (3*P+9). split;[exact (le_n _)|].
 exact (lin3ex4_head.head_seedX n z TD hh cb (P+4) Kz C0 Stop (lin3x04_heads.child_root_empty n K7n RP C12 M) ltac:(clear;lia) Cq4 Wm St SE).
Qed.
Theorem head_empty2 : lin3e670_initial.rootEmpty k C -> C mod 4=2 -> Std n z -> headZ n.
Proof.
 intros RP M (St & SE & _) TD hh cb (C0 & _) Stop. exists (3*P+9). split;[exact (le_n _)|].
 exact (lin3ex4_head.head_seed2X n z TD hh cb (3*P+7) Kz C0 Stop (lin3x52_root.child_root_empty2 n K7n RP C12 M) ltac:(clear;lia) Cq4 St SE).
Qed.
Theorem head_extra1 : ~rootFirst k C -> lin3e696_last.rootFull k C -> C mod 4=1 -> Std n z -> headZ n.
Proof.
 intros NF RM M (St & SE & Wm) TD hh cb (C0 & _) Stop. exists (3*P+9). split;[exact (le_n _)|].
 exact (lin3ex4_head.head_seedX n z TD hh cb (2*P+7) Kz C0 Stop (lin3x04_heads.child_root_extra n K7n NF RM C12 M) ltac:(clear;lia) Cq4 Wm St SE).
Qed.
Theorem head_extra3 : ~rootFirst k C -> lin3e696_last.rootFull k C -> C mod 4=3 -> Std n z -> headS n.
Proof.
 intros NF RM M (St & SE & _) TD hh cb (C0 & _) Stop.
 assert (X:exists rc,lin3w41_head.childRootF n rc) by (eexists;exact (lin3w41_head.child_root_full3 n K7n NF RM C12 M Cq4)). destruct X as (rc & Root).
 exists rc. split;[pose proof (proj2 (proj1 (proj2 Root))) as Rc;cbv zeta in Rc;change (rc<=3*P+7) in Rc;clear -Rc;lia|].
 exact (lin3w41_head.head_stdF n TD hh rc cb _ _ K7n C0 Stop Root St (lin3w07_pair.child_second_any n z Kz SE)).
Qed.
Theorem head_occ1 : C mod 4=1 -> contact4 k -> Std n z -> headO n.
Proof.
 intros M Cc (St & SE & _) TD hh cb (C0 & _) Stop. exists (3*P+9). split;[clear;lia|].
 exact (lin3ex4_ohead.head_occX n z TD hh cb Kz C0 Stop M C12 Cc Cq4 St SE).
Qed.
Theorem head_occ3 : C mod 4=3 -> contact4 k -> lin3e786_switch.secondToll k=true -> lin3w56_head.secondEndsX n -> headO n.
Proof.
 intros M Cc St SE TD hh cb (C0 & _) Stop. exists (6*P+18). split;[exact (le_n _)|].
 exact (lin3ex4_ohead.head_occ3X n z TD hh cb Kz C0 Stop M C12 Cc Cq4 St SE).
Qed.
End Heads.
(* ENTRIES of an occupied root *)
Theorem enter_case n : let k:=level n in 7<=k -> lin3x05_site.occCase k -> lin3w43_face.enterOcc n.
Proof. intros k K OC. apply (lin3w43_face.enter_from_date n K (lin3x05_site.case_odd k OC)). intros U c At. exact (lin3x05_site.occ_enter n U c K OC At). Qed.
(* the checker *)
Definition kidStopT (k:nat) (s:stopKind) (Q:Z) : bool := match s with One|Two|Three|Four|Full|Wide|ThreeLean => true | Lift => if liftT k Q then true else lin3x92_level.tollT k Q | _ => false end.
Definition occRootK (c:Z) (o:rootKind) : bool := match o with Low => ((c=?1)%Z || (c=?3)%Z)%bool | Mid => (c=?3)%Z | High => (c=?1)%Z | _ => false end.
Definition kidFree (k:nat) (r:RegLevel) : bool := rootX (gC r mod 4) (gR r) (gW r) &&& (if isFirst (gR r) then gapT k (gC r) else true).
Definition kidOcc (k:nat) (r:RegLevel) : bool := occRootK (gC r mod 4) (gR r) &&& paidRow (gW r) &&& ogapT k (gC r) &&&
 (if (gC r mod 4=?3)%Z then cutE (direct k (scaleT k) 0) (row 0 r) (callZ r+2)%Z (scaleT k) else true).
Definition kidProdT (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 Nat.eqb (k mod 4) 0 &&& (gC r+4<=?gQ r)%Z &&& (row 0 r+4<=?callZ r)%Z &&& commonT n0 z r &&& childT k (row 2 r) (above z r) z &&& kidStopT k (gS r) (gQ r) &&&
 (if kidFree k r then true else kidOcc k r).
Section Kid.
Variables (n0 z:nat) (r:RegLevel) (src:Q*tape).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation q := (lastTurn k).
Local Notation P := (upperP k).
Lemma kid_free_stop : k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> stopP k (gS r) -> Z.of_nat q=gQ r -> kidStopT k (gS r) (gQ r)=true -> C+4<=q -> 2*(8*k+64)<=C ->
 rootCase k C -> seedGap k -> KidStop n (hhOf (gS r) q) (cbOf (gS r) (PK k)).
Proof.
 intros Kz K4 Pk SP VQ A Cq Big RC Sg. assert (K:7<=k) by (clear - Kz;lia). unfold kidStopT in A.
 destruct (gS r) eqn:Es;try discriminate A;
 first [match type of SP with stopP _ ?s => exact (stop_plain n z s Kz K4 Pk eq_refl SP ltac:(let E0:=fresh in intro E0;discriminate E0) RC Sg) end|exact (stop_leanX n z Kz K4 Pk SP RC Sg)|idtac].
 destruct (liftT k (gQ r)) eqn:E;[exact (stop_plain n z Lift Kz K4 Pk eq_refl SP (fun _=>lift_ok k (gQ r) K Pk VQ E) RC Sg)|exact (stop_goneX n z (gQ r) Kz K4 Pk SP VQ A Cq Big RC Sg)].
Qed.
Lemma kid_occ_stop : k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> stopP k (gS r) -> Z.of_nat q=gQ r -> kidStopT k (gS r) (gQ r)=true -> C+4<=q -> 2*(8*k+64)<=C ->
 C mod 2=1 -> capped k -> lin3x05_child.occGap k -> KidStopO n (hhOf (gS r) q) (cbOf (gS r) (PK k)).
Proof.
 intros Kz K4 Pk SP VQ A Cq Big Odd Ca Og. assert (K:7<=k) by (clear - Kz;lia). assert (Cl:C<q) by (clear - Cq;lia). unfold kidStopT in A.
 destruct (gS r) eqn:Es;try discriminate A;
 first [match type of SP with stopP _ ?s => exact (ostop_plain n z s Kz K4 Pk eq_refl SP Odd Ca Og) end|exact (ostop_two n z Kz K4 Pk SP Odd Ca Og)|exact (ostop_lean n z Kz K4 Pk SP Odd Ca Og)|exact (ostop_lift n z Wide Kz K4 Pk eq_refl SP ltac:(let E0:=fresh in intro E0;discriminate E0) Cl Odd Ca Og)|idtac].
 destruct (liftT k (gQ r)) eqn:E;[exact (ostop_lift n z Lift Kz K4 Pk eq_refl SP (fun _=>lift_ok k (gQ r) K Pk VQ E) Cl Odd Ca Og)|exact (ostop_gone n z (gQ r) Kz K4 Pk SP VQ A Cq Big Odd Ca Og)].
Qed.
Theorem kid_prod_step : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> kidProdT n0 z r=true -> lineStep n z src.
Proof.
 intros Start Nx H. unfold kidProdT in H. cbv zeta in H.
 do 6 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). apply Nat.eqb_eq in H. apply Z.leb_le in A3,A4.
 destruct (reg_parts n0 z r A2) as ((Kz & Z1 & Zb0) & (V & VQ & Cq3 & Big) & Pk & SP & RP & EX & EF & Rw & Fl).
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
   pose proof (kid_free_stop Kz H Pk SP VQ A0 Cq4 Big RC Sg) as Stop.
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
   pose proof (kid_occ_stop Kz H Pk SP VQ A0 Cq4 Big Odd Ca Og) as Stop.
   refine (product_kid_occ n0 z _ _ _ _ _ _ src Kz H Z1 En Stop _ RZ Start Nx).
   destruct Md as [M|(M & Mz)];[exact (head_occ1 n z Kz C12 Cq4 M Cc Sd)|].
   rewrite Mz in B. change (3=?3)%Z with true in B. cbv iota in B. rewrite cut_e in B.
   assert (V2:Z.of_nat (horizonX k)=row 0 r).
   { unfold rowsP in Rw. destruct (gW r);try discriminate B1;[exact (proj1 (lin3w48_c_w12_level.row2 k z _ _ _ _ _ _ K Kz EX EF Rw))|exact (proj1 (lin3w48_c_w37_level.second_only n _ _ _ K EX EF (proj1 Rw) A3))]. }
   exact (head_occ3 n z Kz C12 Cq4 M Cc (proj1 Sd) (ends_X n _ _ _ K C12 M EX EF V2 (proj1 (proj2 Sd)) B)).
Qed.
End Kid.
