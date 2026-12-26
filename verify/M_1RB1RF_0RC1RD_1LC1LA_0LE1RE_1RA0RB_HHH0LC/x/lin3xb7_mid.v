From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e226_space lin3e227_upper lin3e259_index lin3e267_class lin3e288_reserve lin3e34_tr lin3e41_fin lin3e41_tow lin3e514_deficit lin3e525_tick lin3e565_seed lin3e570_chain lin3e570_ready lin3e570_row lin3e570_slots lin3e584_row lin3e630_seed lin3e640_stop lin3e659_bound lin3e664_head lin3e716_iter lin3e716_rear lin3e729_slots lin3e739_lower lin3e739_pay lin3e93_sweep lin3f27_fold lin3f27_link lin3h05_origin lin3h07_young lin3h17_e512_turn lin3h17_e546_gate lin3h18_touch lin3h22_values lin3h32_line lin3h36_four lin3h40_route lin3h51_adm lin3h53_stack lin3h92_meter lin3i25_sizes lin3i27_grow lin3i31_tower lin3i34_ten lin3i35_chain lin3i36_line lin3i36_visit lin3i37_bridge lin3i37_inst lin3i38_kept lin3i38_root lin3i41_bridge lin3i41_eleven lin3i41_prices lin3i41_tenf lin3i41_zone lin3i42_end lin3r_rules lin3v20_mid lin3w09_cut lin3w09_root lin3x03_calls lin3x03_mid lin3x03_root lin3x17_row lin3x21_open lin3x21_size lin3x34_c_h50_bridge lin3x34_c_i37_inst lin3x34_c_i41_zone lin3x34_c_x03_v_i41_tenc lin3x34_cap lin3xb7_cut lin3xb7_root.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e93_sweep lin3e223_place lin3h05_origin lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e226_space lin3e288_reserve lin3e525_tick lin3h17_e512_turn lin3h17_e546_gate lin3h18_touch lin3h22_values.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h36_four lin3h51_adm lin3h40_route.
Local Open Scope nat_scope.
Local Notation ka9 := (level 5).
Local Notation up9 := (lin3e514_deficit.upstairs (level 5)).
Local Notation d9 := (lin3e41_fin.d3K (level 5) 0 0 0).
Local Notation d5 := (lin3e267_class.d5K (level 5) 0 0 0).
Local Notation e6 := (towerD (level 5) 3 0 0 0).
Local Notation e7 := (towerD (level 5) 4 0 0 0).
Local Notation P4 := (Pnx up9).
Local Notation P5 := (Pnx (Pnx up9)).
Local Notation P6 := (Pnx (Pnx (Pnx up9))).
Local Notation P7 := (Pnx (Pnx (Pnx (Pnx up9)))).
Local Notation e3 := (e4 (level 5) 0).
Local Notation lv := lin3e34_tr.lvOf.
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Local Notation ladderG := lin3h32_line.ladderG.
Local Notation KVk := lin3e93_sweep.KV.
Local Notation KEk := lin3e93_sweep.KE.
Local Notation K1k := lin3e93_sweep.K1.
Local Notation carriesR := lin3h40_route.carriesR.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation w8 := (towerD (level 5) 5 0 0 0).
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation present := lin3e570_row.present.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation overRow := lin3e570_chain.overRow.
Local Notation rowsT := lin3h53_stack.rowsT.
Local Notation stackOver := lin3h53_stack.stackOver.
Local Notation stackV := lin3i36_visit.stackV.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Notation callV := lin3i36_line.callV.
Local Notation rowsOf := lin3i36_line.rowsOf.
Local Notation tcnt := lin3i37_bridge.tcnt.
Local Notation tieOK := lin3i37_bridge.tieOK.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation risenOver := lin3i41_bridge.risenOver.
Local Notation farTen := lin3i41_bridge.farTen.
Local Notation atTen := lin3e640_stop.atTen.
Local Notation numbers13 := lin3i37_inst.numbers13.
Local Notation start13 := lin3i37_inst.start13.
Local Notation refusal13 := lin3i37_inst.refusal13.
Local Notation tenFields := lin3i41_tenf.tenFields.
Local Notation irrTenF := lin3i41_tenf.irrTenF.
Local Notation feeRow := lin3i41_prices.feeRow.
Local Notation wordRow := lin3i41_prices.wordRow.
Local Notation noneRow := lin3i41_prices.noneRow.
Local Notation rowP := lin3i25_sizes.rowP.
Local Open Scope nat_scope.
Local Opaque lin3h22_values.amountAt.
Local Notation profile := lin3e584_row.profile.
Local Notation farX := lin3i25_sizes.farX.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation liftsAt ka := (lin3x34_cap.anyLifts ka).
Local Notation tieRows := lin3i42_end.tieRows.
Local Notation presentAll := lin3i42_end.presentAll.
Local Notation liftP := lin3f27_fold.liftP.
From L3 Require Import lin3v20_mid.
Local Notation cutDate := lin3x03_mid.cutDate.
Local Notation cutRow := lin3x03_mid.cutRow.
Unset Lia Cache.
Unset Nia Cache.
Local Notation cutsL := lin3w09_cut.cutsL.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation prefixAt := lin3e664_head.prefixAt.
Local Notation freeAtT := lin3h07_young.freeAtT.
Local Notation kept := lin3e716_rear.kept.
Local Notation rearAfter := lin3e716_iter.rearAfter.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Local Notation rowRuns := lin3f27_link.rowRuns.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation runsZ := lin3e20_zone.runsZ.
From L3 Require Import lin3w09_root.
Local Notation cutsX := lin3xb7_cut.cutsX.
Local Notation callEnd := lin3w09_root.callEnd.
Local Notation bump := lin3i38_root.bump.
Section Call.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation rfd D := (@lin3h17_e512_turn.refund true (level n) D).
Local Notation DL := (2*m+4).
Hypothesis K : 7<=ka.
Hypothesis HD : ka<=16*m+43.
Hypothesis Lim : forall Q, Q<=4*m+11 -> @rootLimit true ka Q.
Hypothesis Room : forall Q, Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q.
Lemma lim0 : forall Q, Q<2*(DL+2)+0 -> @rootLimit true ka Q.
Proof. intros Q H. apply Lim. clear - H. lia. Qed.
Lemma room0 : forall Q, Q<2*(DL+2)+0 -> lin3h05_origin.roomAtO true n Q.
Proof. intros Q H. apply Room. clear - H. lia. Qed.
Theorem to_callEndX d2 r2 (l:list (ldat*Z)) (h:nat) (FbN:N) (R:list run) (t:list lev) (c:Q*tape) ws :
 cutsX (Pnx up) (lin3i36_line.callG n) ((d2,r2)::l) h m m ws ->
 lin3h18_touch.callAmount ka DL (rfd (DL-2))=lin3e570_row.rowIn d2 r2 m ->
 ka<=16*h+43 ->
 lin3i36_visit.stackV (lin3i36_line.callV n FbN) ((d2,r2)::l) R h t c ->
 exists dst, c -[tm]->+ dst /\ callEnd n m FbN (lin3i38_root.bump ws) (runsZ (lin3i38_kept.topP (Pnx up) ((d2,r2)::l)) t R) dst.
Proof.
 intros C EA HU S0.
 pose proof (lin3x03_calls.stack_from h _ _ _ _ _ _ (le_n h) S0) as S1.
 destruct (lin3xb7_cut.cross_bottomL d2 r2 l _ _ h m m ws (lin3x03_calls.callW n h FbN) R t c C
   (lin3x03_calls.call_visitsU n (2*DL+3) K (lin3x03_root.lim_call n m 0 lim0) (lin3x03_root.room_call n m 0 room0) h HU FbN m ltac:(clear;lia)) S1)
   as (u & fv & ws' & T & post & c1 & Ews & Hu & Run1 & (_ & St) & Kp & HP & Vi & Ra & Li & Next).
 subst ws. symmetry in HP.
 pose proof (lin3i38_kept.keep_last d2 r2 u _ m Hu Next) as CK.
 destruct (lin3x03_root.last_callC n m 0 HD K lim0 room0 d2 r2 FbN T post c1 _ _ HP Vi Ra Li CK EA St Kp) as (T1 & post1 & c2 & Run2 & Fr & Y & Kp2).
 rewrite (lin3i38_kept.rear_last d2 r2 u _ m _ Hu) in Kp2.
 pose proof (lin3i38_kept.kept_word d2 r2 u (S m) _ T1 post1 _ _ ltac:(clear - Hu;lia) Kp2
   ltac:(replace (S m-u) with (S (m-u)) by (clear - Hu;lia);cbn [lin3e716_iter.savedCount];f_equal;clear - Hu;lia)) as W2.
 rewrite HP in W2.
 exists c2. split;[exact (progress_trans _ _ _ _ Run1 Run2)|].
 exists T1,post1. split;[exact Fr|]. split;[exact Y|].
 cbn [lin3i38_root.bump lin3f27_fold.rowsRuns]. exact W2.
Qed.
End Call.
Definition midOrbitX n m j (lc lt:rowsT) (qs:list nat) (hc P:nat) (g:nat->Z) (ws:list lin3f27_fold.rowD) : Prop :=
 let ka:=level n in let M:=ka-6 in let d2:=lin3e41_fin.d3K ka j j 0 in
 let amK:=@lin3h22_values.amountAt true ka 0 in let C:=Pnx (lin3e223_place.upperP ka) in
 let h:=hc+tcnt lt qs in
 lin3h53_stack.moved (lin3i27_grow.rowsUp n d2 (dscG ka) 0 (S M)) 10=lc++lt /\
 lin3i36_line.aligned ((d2,amK,13*4^(S M)-3)::lc) hc /\
 lin3i38_kept.topP C ((d2,amK)::rowsOf lc)=P /\ P=rowP C (S (length lc)) /\ length lc+length lt=S M /\
 0<tcnt lt qs /\
 (forall FbN,visitsV P g h (stackV (callV n FbN) ((d2,amK)::rowsOf lc))) /\
 tieOK lt qs P g hc /\
 (forall Q,Q<=4*m+11 -> @rootLimit true ka Q) /\
 (forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q) /\
 cutsX C (lin3i36_line.callG n) ((d2,amK)::rowsOf lc) h m m ws.
Theorem line_midX n m CR v0 j (lc lt:rowsT) (qs:list nat) (hc P:nat) (g:nat->Z) (ws:list lin3f27_fold.rowD) :
 9<=level n<=166 -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert (level n) j -> liftsAt (level n) ->
 midOrbitX n m j lc lt qs hc P g ws -> lin3xb7_root.rootPartR n m CR v0 (bump ws) (bump (bump ws)) ->
 lin3x03_mid.lineMidV n CR v0 j (midRows lt qs (bump ws)).
Proof.
 intros K J Cert Lf (Sh & Al & EP0 & EP & Ln & Tp & Vis & Tie & Lim & Room & Cuts) RP.
 unfold lin3x03_mid.lineMidV.
 intros FbN kd v c Start He1 He2 Ten.
 set (C:=Pnx (lin3e223_place.upperP (level n))) in *. set (M:=level n-6) in *.
 set (T:=dP (profile (level n) (S (level n-7)))) in *. set (Cc:=Pnx T) in *.
 set (d2:=lin3e41_fin.d3K (level n) j j 0) in *.
 set (ff:=dscG (level n) (S (level n-6))) in *.
 destruct (lin3i41_zone.ten_startNF n d2 (dscG (level n)) FbN (level n-6) kd _ c lc lt qs hc P g _ Ten Sh Al (Vis FbN) Tie (le_n _) Tp)
   as (R & v' & w & t & mid & Run1 & St & Far & Rs & AT & VF).
 assert (EA:lin3h18_touch.callAmount (level n) (2*m+4) (@lin3h17_e512_turn.refund true (level n) (2*m+4-2))=rowIn d2 (@lin3h22_values.amountAt true (level n) 0) m).
 { apply (lin3x34_c_i37_inst.call_amount (level n) j j 0 m ltac:(clear - K;lia)). apply Lim. clear. lia. }
 pose proof (lin3xb7_cut.cross_ten _ _ _ _ _ _ _ _ Cuts) as M10. pose proof (lin3x21_size.top_ten _ _ _ _ _ _ Al Ln) as H10.
 destruct (to_callEndX n m ltac:(clear - K;lia) ltac:(clear - K M10;lia) Lim Room d2 _ _ _ FbN R t mid ws Cuts EA ltac:(clear - K H10;lia) St)
   as (c0' & Run2a & CE).
 destruct (RP FbN _ c0' CE) as (c1 & Run2b & Ref). pose proof (progress_evstep_trans _ _ _ _ Run2a Run2b) as Run2.
 fold C in Ref. rewrite EP0 in Ref.
 destruct (tie_present lt qs P g hc t w Tie Rs) as (Pall & Sk & TE).
 pose proof (lin3x34_c_x03_v_i41_tenc.rects_ten n j j 0 j K J Cert Lf (level n-6) (le_n _)) as Rc.
 fold d2 ff in Rc. unfold lin3i35_chain.UfN,lin3i35_chain.KfN in Rc. rewrite Nat.sub_diag in Rc.
 change (13*4^0-4) with 9 in Rc. change (7*4^0-3) with 4 in Rc.
 pose proof (eq_sym (lin3i27_grow.baseT_low n d2 (dscG (level n)) (S (level n-6)))) as E0.
 revert Rc E0 AT VF.
 generalize (lin3i27_grow.baseT n d2 (dscG (level n)) (S (level n-6))).
 generalize (lin3e570_ready.childClock (lin3i27_grow.lowD d2 (dscG (level n)) (S (level n-6))) (lin3i27_grow.lowR n d2 (dscG (level n)) (S (level n-6)))).
 match goal with |- context[rowRect ff ?W _ _ _] => generalize W end.
 intros W x r Rc E0 AT VF.
 pose proof (proj1 (proj2 Rc)) as RA.
 pose proof (lin3x34_c_i41_zone.pair_row ff W x 9 4 Rc (lin3i41_zone.res_row (level n) (level n-6) ltac:(clear - K;lia))
   (lin3i41_zone.mod_row (level n) (S (level n-6))) r w E0 (le_n _) (le_n _) VF) as PR.
 pose proof (lin3i41_eleven.eleven_word ff r v' w RA AT PR) as EW.
 unfold lin3i41_eleven.elevenWord in EW. cbv zeta in EW.
 destruct EW as (Ew & Len & L128 & Gs & Yb & Yr & Chk & Wb & Wr & NS & _).
 assert (FF:lin3e630_seed.fourFund ff r 3).
 { split.
   - intros i Hi. rewrite <-E0. apply (lin3x34_c_h50_bridge.rect_fund _ W _ _ _ Rc i);[clear - Hi;lia|].
     pose proof (Nat.Div0.div_le_mono i 6 2 ltac:(clear - Hi;lia)) as Hd. change (6/2) with 3 in Hd. clear - Hd. lia.
   - rewrite <-E0. exact (proj1 (lin3x34_c_h50_bridge.rect_hit _ W _ _ _ Rc 1 ltac:(clear;lia) ltac:(clear;lia))). }
 assert (ET:dP ff=T) by exact (top_scale (level n) ltac:(clear - K;lia)).
 assert (ES:dP ff=rowP C (S (S M))) by exact (lin3i34_ten.dsc_size (level n) (S (level n-6))).
 assert (EC:rowP C (S (S (S M)))=Pnx (dP ff)) by (rewrite ES;reflexivity).
 destruct Far as (sk & pk & tt & rho & KC & Hr & PB & Suf).
 fold C M in PB,Suf. rewrite EC in PB,Suf. rewrite EC in He2. rewrite <-ES in He1.
 destruct (far_window kd sk pk tt _ (Pnx (dP ff)) rho KC) as (NS' & Pw).
 assert (Band:lin3e739_pay.looseBand (Pnx (dP ff))
   (Z.to_N (lin3e570_slots.sentAt ff r 3 (N.of_nat v')-lin3e227_upper.tollL (Pnx (dP ff))))).
 { refine (lin3e739_lower.paid_loose ff r 3 v' pk RA _ PB FF NS).
   clear - KC He1 L128. destruct KC as [(_ & _ & X & _)|[(_ & _ & X & _)|(_ & _ & X & _)]];lia. }
 assert (LL:liftP (length (tieL lt qs)) P=dP ff).
 { rewrite tie_len,EP,lift_row,ES. f_equal. clear - Ln. fold M in Ln. lia. }
 rewrite <-(tie_len lt qs) in Sk. rewrite Ew in Sk.
 revert Ref Pall Sk LL Gs Yb Yr Chk Wb Wr Band Suf Pw Len TE.
 unfold Cc. rewrite <-ET. intros.
 eexists (bump (bump ws)),(tieL lt qs),P,t,R,c1.
 eexists _,_,_,_,_,_.
 split;[exact (progress_trans _ _ _ _ Run1 Run2)|].
 split;[exact Ref|]. split;[exact Pall|]. split;[split;[rewrite TE;reflexivity|exists t,w;exact Rs]|]. split;[exact LL|].
 split;[exact Sk|]. split;[exact Len|]. split;[exact Gs|]. split;[exact Yb|]. split;[exact Yr|].
 split;[exact Chk|]. split;[exact Wb|]. split;[exact Wr|]. split;[exact Band|]. split;[exact Suf|].
 split;[exact NS'|exact Pw].
Qed.
