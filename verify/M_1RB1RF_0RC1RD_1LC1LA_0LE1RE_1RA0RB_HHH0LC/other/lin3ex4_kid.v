From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e35_kap lin3e368_origin lin3e36_res lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e573_order lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e696_law lin3e699_guard lin3e700_space lin3e728_guard lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_stop lin3e787_visit lin3e83_law lin3e91_chain lin3e9_unit lin3ex4_head lin3f01_enter lin3f01_guard lin3f01_site lin3f01_sweep lin3f02_last lin3f02_site lin3f03_guard lin3f18_sweep lin3f27_fold lin3f27_link lin3i22_rear lin3k_phi lin3r_rules lin3v04_band lin3v05_end lin3v15_empty lin3v18_second lin3v19_floor lin3v19_hbot lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows lin3v23_unpaid lin3w07_pair lin3w11_rows lin3w14_head lin3w14_stop lin3w23_marker lin3w24_tight lin3w32_cstop lin3w32_cthree lin3w36_dec lin3w37_chain lin3w37_stop lin3w41_head lin3w41_stop lin3w48_c_w12_level lin3w48_c_w14_dec lin3w48_c_w14_facts lin3w48_c_w17_rest lin3w48_c_w17_step lin3w48_c_w24_two lin3w48_c_w36_level lin3w48_c_w36_test lin3w48_c_w37_level lin3w48_c_w39_tight lin3w48_c_w41_level lin3w48_c_w44_tight lin3w48_fast lin3w56_head lin3x04_dec lin3x04_exits lin3x04_heads lin3x04_site lin3x04_step lin3x04_stop lin3x05_case lin3x05_child lin3x05_guard lin3x05_law lin3x05_merge lin3x05_site lin3x05_slot lin3x05_stopf lin3x32_frame lin3x52_root lin3y03_gap lin3y03_kid lin3y03_level lin3y03_num.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi.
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
Definition stopK (s:stopKind) : bool := match s with One|Two|Three|Four|Full|Wide|Lift => true | _ => false end.
Definition stopM (s:stopKind) : option lin3e787_stop.stopKind := match s with
 | One => Some lin3e787_stop.CrossOne | Two => Some lin3e787_stop.CrossTwo | Three => Some lin3e787_stop.CrossThree | Four => Some lin3e787_stop.CrossFour | Full => Some lin3e787_stop.MergeTwo | _ => None end.
Lemma size_ok k s : 7<=k -> 33<=cbOf s (PK k)<=4*PK k+9 /\ 8*lastTurn k+36<=2*hhOf s (lastTurn k)<=8*lastTurn k+42.
Proof. intro K. pose proof (lin3x04_step.pk_big k K) as B. destruct s;cbn [lin3y03_kid.hhOf lin3y03_kid.cbOf];(split;[clear -B;lia|clear;lia]). Qed.
Lemma guard_of n mode : let k:=level n in let q:=lastTurn k in 7<=k -> lin3e787_stop.chooseStop k q=mode -> lin3f01_guard.tailArith k q mode ->
 lin3f03_guard.tailFour k q mode -> lin3f01_site.tailGuard n q mode.
Proof. intros k q K Cs _ F. pose proof (lin3f03_guard.last_four n K) as G. cbv zeta in G. fold k q in G. rewrite Cs in G. exact (G F). Qed.
Theorem stop_mode n z s mode : let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> stopM s=Some mode -> stopP k s ->
 lin3x04_site.siteLaw n mode /\ (rootCase k (rootDate k) -> seedGap k -> lin3v19_hbot.childStopH n mode (hhOf s q) (cbOf s (PK k))) /\
 (rootFirst k (rootDate k) -> lin3w14_stop.childStopT n mode (hhOf s q) (cbOf s (PK k))).
Proof.
 intros k q Ek K4 Pk Em SP. assert (K:7<=k) by (clear -Ek;lia).
 pose proof (lin3w23_marker.last_marker k K Pk) as Lm.
 pose proof (fun hh H=>lin3x04_stop.turns_any n z hh Ek H) as U4. cbv zeta in U4. fold k q in U4.
 pose proof (U4 (18+4*q) ltac:(clear;lia)) as U18. pose proof (U4 (19+4*q) ltac:(clear;lia)) as U19. pose proof (U4 (20+4*q) ltac:(clear;lia)) as U20. clear U4.
 pose proof (proj2 (proj1 (size_ok k s K))) as Cb.
 destruct s;try discriminate Em;injection Em as <-;cbn [stopP] in SP;cbv zeta in SP;cbn [lin3y03_kid.hhOf lin3y03_kid.cbOf] in *.
 - destruct SP as (Cs & Ta). split;[exact (lin3x04_site.site_law_guard n _ K K4 Cs (guard_of n _ K Cs Ta (lin3f03_guard.arith_four k q _ Ta)))|].
   split;[intros RC Sg;exact (lin3x04_stop.child_stop_one n z Ek K4 Cs Ta Lm RC Sg)|].
   intro Fi. exact (lin3w14_stop.stopT_of_exit n _ _ _ K Cb Lm Fi (lin3x04_exits.one_exit n K K4 Cs Ta U18) U18).
 - destruct SP as (Cs & Ta). split;[exact (lin3x04_site.site_law_guard n _ K K4 Cs (guard_of n _ K Cs Ta (lin3f03_guard.arith_four k q _ Ta)))|].
   split;[intros RC Sg;exact (lin3v19_hbot.child_stop_two n K K4 Cs Ta U19 RC Sg)|].
   intro Fi. exact (lin3w14_stop.child_stopT_two n K K4 Cs Ta U19 Fi).
 - destruct SP as (Cs & Ta). split;[exact (lin3x04_site.site_law_guard n _ K K4 Cs (guard_of n _ K Cs Ta (lin3f03_guard.arith_four k q _ Ta)))|].
   split;[intros RC Sg;exact (lin3w32_cstop.child_stop_three n z Ek K4 Cs Ta Lm RC Sg)|].
   intro Fi. exact (lin3w14_stop.stopT_of_exit n _ _ _ K Cb Lm Fi (lin3w32_cthree.three_exit n K K4 Cs Ta U20) U20).
 - destruct SP as (Cs & Ta). split;[exact (lin3x04_site.site_law_guard n _ K K4 Cs (guard_of n _ K Cs Ta (lin3f03_guard.arith_four k q _ Ta)))|].
   split;[intros RC Sg;exact (lin3v19_hbot.child_stop_fourH n K K4 Cs Ta RC Sg)|].
   intro Fi. exact (lin3w48_c_w44_tight.child_stopT_four n K K4 Cs Ta Lm Fi).
 - pose proof (proj1 SP) as B. split;[exact (lin3x04_site.site_law_merge n K K4 B)|].
   split;[intros RC Sg;exact (lin3x04_stop.child_stop_merge n z Ek K4 B RC Sg)|].
   intro Fi. exact (lin3w14_stop.stopT_of_exit n _ _ _ K Cb Lm Fi (lin3x04_exits.merge_exit n K K4 B U20) U20).
Qed.
Theorem stopX n z s : let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> stopK s=true -> stopP k s -> (s=Lift -> 0<lastMark k (S q)) -> rootCase k (rootDate k) -> seedGap k ->
 exists TD:tailRel,lin3w37_stop.siteLawX n TD /\ lin3w37_stop.childStopX n TD (hhOf s q) (cbOf s (PK k)).
Proof.
 intros k q Ek K4 Pk Sk SP Mk RC Sg.
 destruct (stopM s) as [mode|] eqn:Em.
 - destruct (stop_mode n z s mode Ek K4 Pk Em SP) as (Law & Stop & _).
   exists (fun U=>lin3f01_site.tailData n q (lin3e787_visit.lastRear k U) mode).
   split;[exact Law|exact (lin3w37_stop.stop_of_mode n mode _ _ (Stop RC Sg))].
 - destruct s;try discriminate Em;try discriminate Sk;cbn [stopP] in SP;cbv zeta in SP;cbn [lin3y03_kid.hhOf lin3y03_kid.cbOf].
   + destruct (lin3w48_c_w37_level.wide_sides n z Ek Pk SP) as (Rm & U4 & Ln).
     exists (lin3w37_stop.wideTail n). split;[exact (lin3w37_stop.wide_child_site n z Ek K4 SP Rm Ln RC Sg)|exact (lin3w37_stop.wide_child_stop n z Ek K4 SP Rm U4 Ln RC Sg)].
   + destruct (lin3w48_c_w41_level.lift_sides n z Ek) as (Rm & U4). pose proof (Mk eq_refl) as Ln.
     exists (lin3w37_stop.wideTail n). split;[exact (lin3w41_stop.lift_child_site n z Ek K4 SP Rm Ln RC Sg)|exact (lin3w41_stop.lift_child_stop n z Ek K4 SP Rm U4 Ln RC Sg)].
Qed.
Lemma cut_second n X F U2 : let k:=level n in 7<=k -> pK k=X -> Z.of_nat (finalK k)=F -> lin3w48_c_w12_level.cutT k 0 U2 (F+1)%Z X=true ->
 0<wideMarker (secondD k) (initialUpper k) (finalK k) /\ (lin3e227_upper.tollL (lin3e41_tow.dP (secondD k))<=lin3e573_order.valueAt (secondD k) (initialUpper k) (horizonX k) (horizonX k/2))%Z /\
 (lin3e573_order.valueAt (secondD k) (initialUpper k) (finalK k) 0<=lin3e9_unit.AP (lin3e41_tow.dP (secondD k)))%Z /\ Z.of_nat (horizonX k)=U2 /\ (9<=U2)%Z.
Proof.
 intros k K EX EF P. pose proof (lin3w48_c_w12_level.cutT_low _ _ _ _ _ P) as Lo.
 destruct (lin3w48_c_w12_level.cut_facts k 0 (Z.to_nat U2) (S (finalK k)) U2 (F+1)%Z X K EX ltac:(clear -Lo;lia) ltac:(clear -EF;lia) P) as (h & Eh & S0 & H1 & H2 & H3 & Zr & N & J).
 destruct (lin3w11_rows.second_cut k h K S0 H1) as (Eu & _). pose proof (lin3w11_rows.row_second k K) as R.
 assert (Ef:S (finalK k)-1=finalK k) by (clear;lia). rewrite Ef in Zr.
 split;[exact (lin3w11_rows.row_wide k 0 _ _ (finalK k) K R ltac:(clear -N J;lia) Zr)|].
 split;[rewrite Eu;exact (lin3w11_rows.row_high k 0 _ _ (S h) (S h/2) K R ltac:(pose proof (Nat.Div0.mul_div_le (S h) 2);lia) H1)|].
 split;[exact (lin3w11_rows.row_zero k 0 _ _ (finalK k) K R Zr)|]. split;[rewrite Eu,<-Eh;clear -Lo;lia|exact Lo].
Qed.
Section Rows.
Variables (n0 z:nat) (r:RegLevel).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation X := (scaleT k).
Local Notation F := (callZ r).
Local Notation U2 := (row 0 r).
Local Notation U3 := (row 1 r).
Local Notation U4 := (row 2 r).
Local Notation us := (above z r).
Hypothesis Kz : k=z+7.
Hypothesis K : 7<=k.
Hypothesis Zc : (Z.of_nat z<=1000000)%Z.
Hypothesis EX : pK k=X.
Hypothesis EF : Z.of_nat (finalK k)=F.
Hypothesis Ct : childT k U4 us z=true.
Hypothesis Fl : lin3w48_c_w12_level.fronts U4 us z=F1.
Definition paidRow (w:rowKind) : bool := match w with Paid|Odd3 => true | _ => false end.
Theorem rows_std : paidRow (gW r)=true -> rowsP n0 z r -> (U2+4<=F)%Z ->
 lin3e786_test.secondOK k=true /\ lin3e786_switch.secondToll k=true /\ lin3w07_pair.secondEnds0 n /\ 0<wideMarker (secondD k) (initialUpper k) (finalK k) /\ entryPrices k z /\
 forall lowa lowb hh cb,2*hh<=8*q+42 -> exists fo ws yhi,lin3w37_chain.childRowsW lowa lowb n z hh cb (21+botMg (vK k))%Z (botFront FE (vK k)) fo yhi ws.
Proof.
 intros Pw Rw Dn. unfold rowsP in Rw. pose proof (lin3f27_fold.botMg_bound (vK k)) as B.
 destruct (gW r);try discriminate Pw.
 - destruct (lin3w48_c_w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF Rw) as (V2 & St & S2 & _).
   destruct (lin3w48_c_w14_facts.second_facts k z X F U2 U3 U4 us K Kz EX EF Rw) as (_ & _ & _ & _ & Wm).
   split;[exact S2|]. split;[exact St|]. split;[exact (lin3w48_c_w14_dec.ends_of n z X F U2 U3 U4 us Kz K EX EF Rw Dn)|]. split;[exact Wm|].
   split;[exact (lin3w48_c_w12_level.level_entry k z X F U2 U3 U4 us K Kz EX EF Rw)|].
   intros lowa lowb hh cb Hh. do 3 eexists. apply lin3w37_chain.rows_paidW.
   exact (lin3v23_rows.child_rows_dec4 lowa lowb n z hh cb (21+botMg (vK k))%Z (botFront FE (vK k)) Kz ltac:(clear -B;lia) (lin3v23_low.low_floorR lowa lowb n z hh cb Kz Hh) Zc
    (lin3w48_c_w14_dec.child_dec n z X F U2 U3 U4 us Kz K EX EF Rw Ct _ Fl)).
 - destruct Rw as (Cu & T). destruct (lin3w48_c_w37_level.second_only n X F U2 K EX EF Cu Dn) as (E2 & St & S2 & SE).
   split;[exact S2|]. split;[exact St|]. split;[exact SE|]. split;[exact (proj1 (cut_second n X F U2 K EX EF Cu))|].
   split;[exact (lin3w48_c_w36_test.level_entry k z X U2 U3 U4 us K Kz EX E2 T)|].
   intros lowa lowb hh cb Hh. do 3 eexists.
   exact (lin3w36_dec.child_rows_decL lowa lowb n z hh cb (21+botMg (vK k))%Z (botFront FE (vK k)) Kz ltac:(clear -B;lia) (lin3v23_low.low_floorR lowa lowb n z hh cb Kz Hh) Zc
    (lin3w48_c_w36_level.child_decL n z X U2 U3 U4 us Kz K EX E2 T Ct Fl)).
Qed.
Theorem rows_low : gW r=Low2 -> rowsP n0 z r ->
 lin3e786_test.secondOK k=true /\ lin3x04_dec.lowDec k /\ entryPrices k z /\
 forall lowa lowb hh cb,2*hh<=8*q+42 -> exists fo ws yhi,lin3w37_chain.childRowsW lowa lowb n z hh cb (21+botMg (lin3v18_second.spentFields k))%Z F1 fo yhi ws.
Proof.
 intros Pw Rw. unfold rowsP in Rw. rewrite Pw in Rw. destruct Rw as (L & T). pose proof (lin3f27_fold.botMg_bound (lin3v18_second.spentFields k)) as B.
 destruct (lin3w48_c_w17_step.low_facts k X F U2 K EX EF L) as (E2 & _ & S2 & Ld).
 split;[exact S2|]. split;[exact Ld|]. split;[exact (lin3w48_c_w17_rest.level_entry k z X U2 U3 U4 us K Kz EX E2 T)|].
 intros lowa lowb hh cb Hh. do 3 eexists. apply lin3w37_chain.rows_paidW.
 exact (lin3v23_rows.child_rows_dec4 lowa lowb n z hh cb (21+botMg (lin3v18_second.spentFields k))%Z F1 Kz ltac:(clear -B;lia) (lin3v23_low.low_floorR lowa lowb n z hh cb Kz Hh) Zc
  (lin3w48_c_w17_step.child_dec_rest n z X U2 U3 U4 us Kz K EX E2 T Ct _ Fl)).
Qed.
End Rows.
Definition isFirst (o:rootKind) : bool := match o with First|FirstOdd => true | _ => false end.
Definition rootX (c:Z) (o:rootKind) (w:rowKind) : bool := match o with
 | First|FirstOdd => (paidRow w || (match w with Low2 => true | _ => false end && (2<=?c)%Z))%bool
 | Void => (paidRow w && ((c=?0)%Z || (c=?2)%Z))%bool | Extra => (paidRow w && ((c=?1)%Z || (c=?3)%Z))%bool | _ => false end.
Definition kidX (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 stopK (gS r) &&& rootX (gC r mod 4) (gR r) (gW r) &&& Nat.eqb (k mod 4) 0 &&& (gC r+4<=?gQ r)%Z &&& (row 0 r+4<=?callZ r)%Z &&& commonT n0 z r &&& childT k (row 2 r) (above z r) z &&&
 (if isFirst (gR r) then gapT k (gC r) else true) &&& match gS r with Lift => liftT k (gQ r) | _ => true end.
Definition rowY (c:Z) (w:rowKind) : bool := match w,c with Paid,0%Z | Paid,1%Z | Tight,0%Z | Tight,2%Z | Tight,3%Z => true | _,_ => false end.
Definition kidY (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 match stopM (gS r) with Some _ => true | None => false end &&& rowY (gC r mod 4) (gW r) &&& isFirst (gR r) &&& Nat.eqb (k mod 4) 0 &&&
 (match gW r with Tight => 0 | _ => row 0 r+4 end<=?match gW r with Tight => 0 | _ => callZ r end)%Z &&& commonT n0 z r &&& childT k (row 2 r) (above z r) z &&&
 match (gC r mod 4)%Z with 2%Z | 3%Z => gapT k (gC r) | _ => true end.
Definition stopO (s:stopKind) : bool := match s with One|Three|Four|Full => true | _ => false end.
Definition rootO (c:Z) (o:rootKind) (w:rowKind) : bool := match w with Paid => match o with Low => ((c=?1)%Z || (c=?3)%Z)%bool | Mid => (c=?3)%Z | _ => false end | _ => false end.
Definition kidO (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 stopO (gS r) &&& rootO (gC r mod 4) (gR r) (gW r) &&& Nat.eqb (k mod 4) 0 &&& (gC r+4<=?gQ r)%Z &&& (row 0 r+4<=?callZ r)%Z &&& commonT n0 z r &&& childT k (row 2 r) (above z r) z &&&
 ogapT k (gC r) &&& (if (gC r mod 4=?3)%Z then cutE (direct k (scaleT k) 0) (row 0 r) (callZ r+2)%Z (scaleT k) else true).
Theorem occ_law_merge n : let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3v04_band.fullBand k q -> lin3x05_child.siteLawO n lin3e787_stop.MergeTwo.
Proof.
 intros k q K Four B U c Site. fold k q.
 destruct (lin3f02_site.four_single n Four) as (E & One).
 destruct (lin3x05_merge.occ_merge_band n U c K B Site) as (mid & Run & h & a & t & g & R & Data & Pay & End).
 destruct (lin3f01_sweep.data_index _ _ _ _ _ _ _ _ _ Data) as (Ea & Hh).
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n K)) as (_ & _ & _ & I0 & _).
 pose proof (lin3f01_site.last_room n K) as Room. fold k q in Room,I0,Ea,Hh.
 assert (X:lin3e368_origin.firstIndex false h=lin3e36_res.i0K k+a).
 { rewrite Ea. unfold lin3f01_enter.trailIndex,lin3e368_origin.pairBase,lin3e368_origin.firstIndex,lin3e368_origin.origin in *. lia. }
 destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) h a t g R mid E One X ltac:(lia) End) as (dst & P & F).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run P)|].
 exists h,a,t,g,R. exact (conj Data (conj Pay F)).
Qed.
Theorem stop_occ n z s : let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> stopO s=true -> stopP k s -> rootDate k mod 2=1 -> lin3x05_site.occCase k -> lin3x05_child.occGap k ->
 exists mode,lin3x05_child.siteLawO n mode /\ lin3x05_child.childStopO n mode (hhOf s q) (cbOf s (PK k)).
Proof.
 intros k q Ek K4 Pk So SP Odd OC Og. assert (K:7<=k) by (clear -Ek;lia).
 pose proof (lin3w23_marker.last_marker k K Pk) as Lm. pose proof (lin3x05_guard.case_cap k K OC) as Ca.
 pose proof (lin3x04_stop.turns_any n z (18+4*q) Ek ltac:(clear;fold k q;lia)) as U18. pose proof (lin3x04_stop.turns_any n z (20+4*q) Ek ltac:(clear;fold k q;lia)) as U20.
 pose proof (proj2 (proj1 (size_ok k s K))) as Cb.
 destruct s;try discriminate So;cbn [stopP] in SP;cbv zeta in SP;cbn [lin3y03_kid.hhOf lin3y03_kid.cbOf] in *.
 - destruct SP as (Cs & Ta). exists lin3e787_stop.CrossOne. split;[exact (lin3x05_law.occ_law_guard n _ K K4 Cs (guard_of n _ K Cs Ta (lin3f03_guard.arith_four k q _ Ta)))|].
   exact (lin3x05_child.stop_of_exitO n _ _ _ K Cb Lm Odd Ca Og (lin3x04_exits.one_exit n K K4 Cs Ta U18) U18).
 - destruct SP as (Cs & Ta). exists lin3e787_stop.CrossThree. split;[exact (lin3x05_law.occ_law_guard n _ K K4 Cs (guard_of n _ K Cs Ta (lin3f03_guard.arith_four k q _ Ta)))|].
   exact (lin3x05_child.stop_of_exitO n _ _ _ K Cb Lm Odd Ca Og (lin3w32_cthree.three_exit n K K4 Cs Ta U20) U20).
 - destruct SP as (Cs & Ta). exists lin3e787_stop.CrossFour. split;[exact (lin3x05_law.occ_law_guard n _ K K4 Cs (guard_of n _ K Cs Ta (lin3f03_guard.arith_four k q _ Ta)))|].
   exact (lin3x05_stopf.occ_stop_four n K K4 Cs Ta Lm Odd Ca Og).
 - pose proof (proj1 SP) as B. exists lin3e787_stop.MergeTwo. split;[exact (occ_law_merge n K K4 B)|].
   exact (lin3x05_child.stop_of_exitO n _ _ _ K Cb Lm Odd Ca Og (lin3x04_exits.merge_exit n K K4 B U20) U20).
Qed.
Lemma ends_X n X F U2 : let k:=level n in 7<=k -> 12<=rootDate k -> rootDate k mod 4=3 -> pK k=X -> Z.of_nat (finalK k)=F -> Z.of_nat (horizonX k)=U2 ->
 lin3w07_pair.secondEnds0 n -> lin3w48_c_w12_level.cutT k 0 U2 (F+2)%Z X=true -> lin3w56_head.secondEndsX n.
Proof.
 intros k K7 C12 M3 EX EF V2 (E5 & E2 & EA & _) T2. fold k in E5,E2,EA.
 unfold lin3w56_head.secondEndsX. cbv zeta. fold k. rewrite (lin3x05_slot.final_next (rootDate k) C12 M3).
 split;[clear -E5;lia|]. unfold lin3e728_guard.endsFit. cbv zeta. split;[exact E2|]. split;[exact EA|].
 destruct (lin3w48_c_w12_level.cut_facts k 0 (horizonX k) (S (S (finalK k))) U2 (F+2)%Z X K7 EX V2 ltac:(clear -EF;lia) T2) as (h & Eh & _ & _ & _ & _ & Zr & _ & _).
 replace (S (S (finalK k))-1) with (S (finalK k)) in Zr by (clear;lia).
 rewrite (lin3x05_slot.final_next (rootDate k) C12 M3). exact (lin3w11_rows.row_zero k 0 _ _ _ K7 (lin3w11_rows.row_second k K7) Zr).
Qed.
Section Kid.
Variables (n0 z:nat) (r:RegLevel) (src:Q*tape).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation q := (lastTurn k).
Local Notation P := (upperP k).
Lemma mod_of a : Z.of_nat C=gC r -> (gC r mod 4=Z.of_nat a)%Z -> C mod 4=a.
Proof. intros V H. rewrite <-V in H. change 4%Z with (Z.of_nat 4) in H. rewrite <-Nat2Z.inj_mod in H. exact (Nat2Z.inj _ _ H). Qed.
Lemma mod_all : Z.of_nat C=gC r -> (C mod 4=0 /\ (gC r mod 4=0)%Z) \/ (C mod 4=1 /\ (gC r mod 4=1)%Z) \/ (C mod 4=2 /\ (gC r mod 4=2)%Z) \/ (C mod 4=3 /\ (gC r mod 4=3)%Z).
Proof.
 intro V. pose proof (mod_of 0 V) as M0. pose proof (mod_of 1 V) as M1. pose proof (mod_of 2 V) as M2. pose proof (mod_of 3 V) as M3. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in M0,M1,M2,M3.
 pose proof (Z.mod_pos_bound (gC r) 4 ltac:(clear;lia)) as B.
 assert (E:(gC r mod 4=0 \/ gC r mod 4=1 \/ gC r mod 4=2 \/ gC r mod 4=3)%Z) by (clear -B;lia).
 destruct E as [E|[E|[E|E]]];auto 10.
Qed.
Ltac fin X := let d:=fresh "dst" in let R:=fresh "R" in let O:=fresh "O" in let H:=fresh "Hd" in destruct X as (d & R & O & H);exists d;split;[exact R|];unfold lin3x32_frame.lineEntry;do 5 eexists;split;[exact O|exact H].
Theorem x_line : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> kidX n0 z r=true -> exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry n z dst.
Proof.
 intros Start Nx H. unfold kidX in H. cbv zeta in H.
 do 8 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). apply Nat.eqb_eq in A5. apply Z.leb_le in A3,A4.
 destruct (reg_parts n0 z r A2) as ((Kz & Z1 & Zb0) & (V & VQ & Cq3 & Big) & Pk & SP & RP & EX & EF & Rw & Fl).
 assert (K:7<=k) by (clear - Kz;lia). assert (Zc:(Z.of_nat z<=1000000)%Z) by (clear - Zb0;lia). assert (C12:12<=C) by (clear - Big;lia).
 assert (Cq4:C+4<=q) by (clear - V VQ A4;lia).
 assert (RC:rootCase k C).
 { unfold rootP in RP. cbv zeta in RP. destruct (gR r);try discriminate A6;[left|left|right;left|right;right];first [exact RP|exact (proj2 RP)]. }
 assert (Sg:seedGap k).
 { destruct (isFirst (gR r)) eqn:If;[exact (gap_ok k (gC r) K Pk V A0)|]. intro Fi. exfalso.
   unfold rootP in RP. cbv zeta in RP. destruct (gR r);try discriminate A6;try discriminate If;[exact (proj1 RP Fi)|exact (proj1 (lin3v15_empty.empty_not_first k C K RP) Fi)]. }
 assert (Mk:gS r=Lift -> 0<lastMark k (S q)) by (intro E;rewrite E in A;exact (lift_ok k (gQ r) K Pk VQ A)).
 destruct (stopX n z (gS r) Kz A5 Pk H SP Mk RC Sg) as (TD & Law & Stop).
 destruct (size_ok k (gS r) K) as (C0 & Hh).
 set (hh:=hhOf (gS r) q) in *. set (cb:=cbOf (gS r) (PK k)) in *. clearbody hh cb.
 destruct (paidRow (gW r)) eqn:Pw.
 - destruct (rows_std n0 z r Kz K Zc EX EF A1 Fl Pw Rw A3) as (S2 & St & SE & Wm & EP & Rows).
   destruct (Rows lin3v23_rows.lowaS lin3v23_head.lowbZ hh cb (proj2 Hh)) as (fo & ws & yhi & RZ).
   destruct (Rows lin3v23_rows.lowaS lin3v23_rows.lowbS hh cb (proj2 Hh)) as (fo' & ws' & yhi' & RS). clear Rows.
   assert (C32:32<=cb) by (clear -C0;lia).
   unfold rootP in RP. cbv zeta in RP. unfold rootX in A6. rewrite Pw in A6. destruct (mod_all V) as [(M & Mz)|[(M & Mz)|[(M & Mz)|(M & Mz)]]];rewrite Mz in A6;destruct (gR r);try discriminate A6.
   all: first
   [ fin (lin3ex4_head.child_step_genZX n0 z TD hh cb fo ws yhi src Kz A5 Z1 C0 Hh EP S2 RC Law Stop RP C12 Cq3 (or_introl M) St SE RZ Start Nx)
   | fin (lin3ex4_head.child_step_genZX n0 z TD hh cb fo ws yhi src Kz A5 Z1 C0 Hh EP S2 RC Law Stop RP C12 Cq3 (or_intror (conj M Wm)) St SE RZ Start Nx)
   | fin (lin3w37_chain.child_step_genX n0 z TD hh _ cb fo' ws' yhi' src Kz A5 Z1 C0 Hh EP S2 RC Law Stop (lin3v19_hbot.child_root_twoH n cb K RP C12 M) St SE RS Start Nx)
   | fin (lin3w37_chain.child_step_genX n0 z TD hh _ cb fo' ws' yhi' src Kz A5 Z1 C0 Hh EP S2 RC Law Stop (lin3v19_hbot.child_root_threeH n cb K C32 RP C12 M Cq3) St SE RS Start Nx)
   | fin (lin3ex4_head.child_step_genSX n0 z TD hh cb (P+4) fo ws yhi src Kz A5 Z1 C0 Hh EP S2 RC Law Stop (lin3x04_heads.child_root_empty n K RP C12 M) ltac:(clear;lia) Cq4 Wm St SE RZ Start Nx)
   | fin (lin3ex4_head.child_step_genSX n0 z TD hh cb (2*P+7) fo ws yhi src Kz A5 Z1 C0 Hh EP S2 RC Law Stop (lin3x04_heads.child_root_extra n K (proj1 RP) (proj2 RP) C12 M) ltac:(clear;lia) Cq4 Wm St SE RZ Start Nx)
   | fin (lin3ex4_head.child_step_genS2X n0 z TD hh cb (3*P+7) fo ws yhi src Kz A5 Z1 C0 Hh EP S2 RC Law Stop (lin3x52_root.child_root_empty2 n K RP C12 M) ltac:(clear;lia) Cq4 St SE RZ Start Nx)
   | fin (lin3w41_head.child_step_genF n0 z TD hh _ cb fo' ws' yhi' src Kz A5 Z1 C0 Hh EP S2 RC Law Stop (lin3w41_head.child_root_full3 n K (proj1 RP) (proj2 RP) C12 M Cq4) St SE RS Start Nx) ].
 - assert (Lw:gW r=Low2 /\ isFirst (gR r)=true /\ (2<=gC r mod 4)%Z).
   { unfold rootX in A6. rewrite Pw in A6. destruct (gR r);try discriminate A6;destruct (gW r);try discriminate A6;(split;[reflexivity|split;[reflexivity|apply Z.leb_le;exact A6]]). }
   destruct Lw as (Lw & If & C2).
   assert (Fi:rootFirst k C) by (unfold rootP in RP;cbv zeta in RP;destruct (gR r);try discriminate If;exact RP).
   destruct (rows_low n0 z r Kz K Zc EX EF A1 Fl Lw Rw) as (S2 & Ld & EP & Rows).
   destruct (Rows lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU hh cb (proj2 Hh)) as (fo & ws & yhi & RU). clear Rows.
   assert (C32:32<=cb) by (clear -C0;lia).
   destruct (mod_all V) as [(M & Mz)|[(M & Mz)|[(M & Mz)|(M & Mz)]]];[exfalso;clear -Mz C2;lia|exfalso;clear -Mz C2;lia| |].
   + fin (lin3ex4_head.child_step_genUX n0 z TD hh _ cb fo ws yhi src Kz A5 Z1 C0 Hh EP S2 RC Law Stop (lin3v19_hbot.child_root_twoH n cb K Fi C12 M) Ld RU Start Nx).
   + fin (lin3ex4_head.child_step_genUX n0 z TD hh _ cb fo ws yhi src Kz A5 Z1 C0 Hh EP S2 RC Law Stop (lin3v19_hbot.child_root_threeH n cb K C32 Fi C12 M Cq3) Ld RU Start Nx).
Qed.
Theorem y_line : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> kidY n0 z r=true -> exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry n z dst.
Proof.
 intros Start Nx H. unfold kidY in H. cbv zeta in H.
 do 7 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). apply Nat.eqb_eq in A3. apply Z.leb_le in A2.
 destruct (reg_parts n0 z r A1) as ((Kz & Z1 & Zb0) & (V & VQ & Cq3 & Big) & Pk & SP & RP & EX & EF & Rw & Fl).
 assert (K:7<=k) by (clear - Kz;lia). assert (Zc:(Z.of_nat z<=1000000)%Z) by (clear - Zb0;lia). assert (C12:12<=C) by (clear - Big;lia).
 assert (Fi:rootFirst k C) by (unfold rootP in RP;cbv zeta in RP;destruct (gR r);try discriminate A4;exact RP).
 assert (RC:rootCase k C) by (left;exact Fi).
 destruct (stopM (gS r)) as [mode|] eqn:Em;[|discriminate H].
 destruct (stop_mode n z (gS r) mode Kz A3 Pk Em SP) as (Law & StopH & StopT). specialize (StopT Fi).
 destruct (size_ok k (gS r) K) as (C0 & Hh).
 set (hh:=hhOf (gS r) q) in *. set (cb:=cbOf (gS r) (PK k)) in *. clearbody hh cb. assert (C32:32<=cb) by (clear -C0;lia).
 unfold rowsP in Rw. unfold rowY in A5.
 destruct (gW r) eqn:Ew;try (destruct (gC r mod 4)%Z as [|[p|p|]|];discriminate A5).
 - destruct (lin3w48_c_w12_level.row2 k z _ _ _ _ _ _ K Kz EX EF Rw) as (V2 & St & S2 & _).
   assert (Dn:(row 0 r+4<=callZ r)%Z) by exact A2.
   assert (Cu:lin3w48_c_w12_level.cutT k 0 (row 0 r) (callZ r+1)%Z (scaleT k)=true) by exact (proj1 (lin3w48_c_w12_level.parts k z _ _ _ _ _ _ K Kz Rw)).
   destruct (cut_second n _ _ _ K EX EF Cu) as (Wm & Tl & Zr & E2 & Lo).
   pose proof (lin3w48_c_w12_level.level_entry k z _ _ _ _ _ _ K Kz EX EF Rw) as EP.
   pose proof (fun fr=>lin3w48_c_w14_dec.child_dec n z _ _ _ _ _ _ Kz K EX EF Rw A0 fr Fl) as Dec.
   destruct (mod_all V) as [(M & Mz)|[(M & Mz)|[(M & Mz)|(M & Mz)]]];rewrite Mz in A5;try discriminate A5.
   + assert (SP2:lin3w24_tight.secondEndsP n).
     { unfold lin3w24_tight.secondEndsP. cbv zeta. fold k. split;[clear -EF E2 Dn;lia|]. unfold lin3w24_tight.endsPaid. cbv zeta.
       split;[pose proof (Nat.div_le_lower_bound (horizonX k) 2 2 ltac:(clear;lia) ltac:(clear -E2 Lo;lia)) as D;exact D|]. split;[exact Tl|exact Zr]. }
     fin (lin3w48_c_w39_tight.child_step_genT0 n0 z mode hh cb src Kz A3 Z1 Zc C0 Hh EP S2 RC Law StopT Fi C12 Cq3 M St SP2 (Dec _) Start Nx).
   + fin (lin3w14_head.child_step_genT n0 z mode hh cb src Kz A3 Z1 Zc C0 Hh EP S2 RC Law StopT Fi C12 Cq3 M Wm St (lin3w48_c_w14_dec.ends_of n z _ _ _ _ _ _ Kz K EX EF Rw Dn) (Dec _) Start Nx).
 - destruct Rw as (Pt & T & _). destruct (lin3w48_c_w24_two.paid_facts k _ _ _ K EX EF Pt) as (E2 & St & S2 & SP2).
   pose proof (lin3w48_c_w17_rest.level_entry k z _ _ _ _ _ K Kz EX E2 T) as EP.
   pose proof (fun fr=>lin3w48_c_w17_step.child_dec_rest n z _ _ _ _ _ Kz K EX E2 T A0 fr Fl) as Dec.
   destruct (mod_all V) as [(M & Mz)|[(M & Mz)|[(M & Mz)|(M & Mz)]]];rewrite Mz in A5,A;try discriminate A5.
   + fin (lin3w48_c_w39_tight.child_step_genT0 n0 z mode hh cb src Kz A3 Z1 Zc C0 Hh EP S2 RC Law StopT Fi C12 Cq3 M St SP2 (Dec _) Start Nx).
   + fin (lin3w24_tight.child_step_gen4T n0 z mode hh _ cb src Kz A3 Z1 Zc C0 Hh EP S2 RC Law (StopH RC (gap_ok k (gC r) K Pk V A)) (lin3v19_hbot.child_root_twoH n cb K Fi C12 M) St SP2 (Dec _) Start Nx).
   + fin (lin3w24_tight.child_step_gen4T n0 z mode hh _ cb src Kz A3 Z1 Zc C0 Hh EP S2 RC Law (StopH RC (gap_ok k (gC r) K Pk V A)) (lin3v19_hbot.child_root_threeH n cb K C32 Fi C12 M Cq3) St SP2 (Dec _) Start Nx).
Qed.
Theorem o_line : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> kidO n0 z r=true -> exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry n z dst.
Proof.
 intros Start Nx H. unfold kidO in H. cbv zeta in H.
 do 8 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). apply Nat.eqb_eq in A5. apply Z.leb_le in A3,A4.
 destruct (reg_parts n0 z r A2) as ((Kz & Z1 & Zb0) & (V & VQ & Cq3 & Big) & Pk & SP & RP & EX & EF & Rw & Fl).
 assert (K:7<=k) by (clear - Kz;lia). assert (Zc:(Z.of_nat z<=1000000)%Z) by (clear - Zb0;lia). assert (C12:12<=C) by (clear - Big;lia).
 assert (Cq4:C+4<=q) by (clear - V VQ A4;lia).
 unfold rowsP in Rw. destruct (gW r) eqn:Ew;try (destruct (gR r);discriminate A6).
 destruct (lin3w48_c_w12_level.row2 k z _ _ _ _ _ _ K Kz EX EF Rw) as (V2 & St & S2 & _).
 pose proof (lin3w48_c_w12_level.level_entry k z _ _ _ _ _ _ K Kz EX EF Rw) as EP.
 pose proof (fun fr=>lin3w48_c_w14_dec.child_dec n z _ _ _ _ _ _ Kz K EX EF Rw A1 fr Fl) as Dec.
 pose proof (lin3w48_c_w14_dec.ends_of n z _ _ _ _ _ _ Kz K EX EF Rw A3) as SE.
 pose proof (ogap_ok k (gC r) K Pk V A0) as Og.
 destruct (size_ok k (gS r) K) as (C0 & Hh).
 assert (Occ:C mod 2=1 /\ lin3x05_site.occCase k /\ (lin3x05_guard.contact k<=4*4^Z.of_nat P)%Z /\ (C mod 4=1 \/ C mod 4=3 /\ (gC r mod 4=3)%Z)).
 { unfold rootP in RP. cbv zeta in RP.
   destruct (mod_all V) as [(M & Mz)|[(M & Mz)|[(M & Mz)|(M & Mz)]]];rewrite Mz in A6;destruct (gR r);try discriminate A6;
   (split;[clear -M;pose proof (Nat.div_mod_eq C 4);pose proof (Nat.div_mod_eq C 2);pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia|]).
   - destruct (lin3x05_case.case_one k K M RP) as (O & Cc). auto.
   - destruct (lin3x05_case.case_three_low k K M RP St) as (O & Cc). auto.
   - destruct (lin3x05_case.case_three_middle k K M RP St) as (O & Cc). auto. }
 destruct Occ as (Odd & OC & Cc & Md).
 destruct (stop_occ n z (gS r) Kz A5 Pk H SP Odd OC Og) as (mode & Law & Stop).
 set (hh:=hhOf (gS r) q) in *. set (cb:=cbOf (gS r) (PK k)) in *. clearbody hh cb.
 destruct Md as [M|(M & Mz)].
 - fin (lin3x05_child.child_step_genO n0 z mode hh cb src Kz A5 Z1 Zc C0 Hh EP S2 OC Law Stop M C12 Cc Cq4 St SE (Dec _) Start Nx).
 - rewrite Mz in A. change (3=?3)%Z with true in A. cbv iota in A. rewrite cut_e in A.
   fin (lin3w56_head.child_step_genO3 n0 z mode hh cb src Kz A5 Z1 Zc C0 Hh EP S2 OC Law Stop M C12 Cc Cq4 St (ends_X n _ _ _ K C12 M EX EF V2 SE A) (Dec _) Start Nx).
Qed.
End Kid.
Definition kid_all := (stop_mode,stopX,stop_occ,x_line,y_line,o_line).
