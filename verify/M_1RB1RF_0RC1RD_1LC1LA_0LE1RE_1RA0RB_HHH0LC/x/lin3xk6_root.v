(* lin3xk6_root (written by work/lin3xk6/gen_mid.py): lin3xf4_root with row two leaned: the leaned row goes through the root call in the free tail *)
From L3 Require lin3i42_end lin3i41_tenf lin3e226_space lin3i41_bridge lin3e105_skel lin3e51_wakef lin3h100_zone lin3e572_start lin3e626_kind lin3e659_bound lin3xk6_cut lin3xk6_link lin3ex6_mid.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_budget lin3e267_law lin3e272_lift lin3e34_tr lin3e41_fin lin3e41_tow lin3e525_tick lin3e570_ready lin3e570_row lin3e570_slots lin3e584_row lin3e630_seed lin3e716_iter lin3e739_lower lin3e739_pay lin3f27_fold lin3h05_origin lin3h07_young lin3h15_e504_class lin3h15_e504_hist lin3h16_e507_seq lin3h17_e512_turn lin3h17_e546_gate lin3h18_cycle lin3h18_touch lin3h22_values lin3h42_rect lin3h50_bridge lin3h53_stack lin3i25_sizes lin3i27_grow lin3i31_cert lin3i31_tower lin3i34_ten lin3i35_chain lin3i36_line lin3i36_visit lin3i37_bridge lin3i37_inst lin3i38_kept lin3i38_root lin3i41_eleven lin3i41_zone lin3r_rules lin3v20_mid lin3w09_cut lin3x03_calls lin3x03_mid lin3x03_root lin3x03_v_i41_tenc.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3h05_origin lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e525_tick lin3h17_e512_turn lin3h17_e546_gate lin3h18_touch lin3h18_cycle lin3h22_values.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h42_rect.
Local Open Scope nat_scope.
Local Notation lv := lin3e34_tr.lvOf.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Open Scope nat_scope.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation rowsT := lin3h53_stack.rowsT.
Local Notation stackV := lin3i36_visit.stackV.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Notation callV := lin3i36_line.callV.
Local Notation rowsOf := lin3i36_line.rowsOf.
Local Notation tcnt := lin3i37_bridge.tcnt.
Local Notation tieOK := lin3i37_bridge.tieOK.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation rowP := lin3i25_sizes.rowP.
Local Open Scope nat_scope.
Local Opaque lin3h22_values.amountAt.
Local Notation profile := lin3e584_row.profile.
Local Notation liftsAt ka := (lin3e272_lift.frozenLifts (lin3e272_lift.contactWidth ka) (ka+9) 0 (lin3e267_law.target ka 1)).
Local Notation liftP := lin3f27_fold.liftP.
From L3 Require Import lin3v20_mid.
Unset Lia Cache.
Unset Nia Cache.
Local Notation cutsL := lin3w09_cut.cutsL.
Local Notation freeAtT := lin3h07_young.freeAtT.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation runsZ := lin3e20_zone.runsZ.
Section Call.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation rfd D := (@lin3h17_e512_turn.refund true (level n) D).
Local Notation DL := (2*m+4).
Local Notation paidRoot D := (lv up (lin3e525_tick.afterCarry up (@due true (level n) (2*D+3))
  (@lin3h15_e504_class.writes true (level n) (2*D+3) (S (S D))) (@lin3h16_e507_seq.fee true (level n) D))).
Local Notation callEnd := (lin3w09_root.callEnd n m).
Hypothesis K : 7<=ka.
Hypothesis HD : ka<=16*m+43.
Hypothesis Lim : forall Q, Q<=4*m+11 -> @rootLimit true ka Q.
Hypothesis Room : forall Q, Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q.
Lemma lim0 : forall Q, Q<2*(DL+2)+0 -> @rootLimit true ka Q.
Proof. intros Q H. apply Lim. clear - H. lia. Qed.
Lemma room0 : forall Q, Q<2*(DL+2)+0 -> lin3h05_origin.roomAtO true n Q.
Proof. intros Q H. apply Room. clear - H. lia. Qed.
Theorem to_callEndN d2 r2 (l:list (ldat*Z)) (h:nat) (FbN:N) (R:list run) (t:list lev) (c:Q*tape) x ws :
 lin3xk6_cut.cutsN (Pnx up) (lin3i36_line.callG n) ((d2,r2)::l) h m m (d2,r2,x) ws ->
 callAmount ka DL (rfd (DL-2))=lin3e570_row.rowIn d2 r2 m ->
 ka<=16*h+43 ->
 lin3i36_visit.stackV (lin3i36_line.callV n FbN) ((d2,r2)::l) R h t c ->
 exists dst, c -[tm]->+ dst /\ callEnd FbN [] (lin3xk6_link.leanRow d2 r2 x (S m) (rowsRuns ws (runsZ (lin3i38_kept.topP (Pnx up) ((d2,r2)::l)) t R))) dst.
Proof.
 intros C EA HU S0.
 pose proof (lin3x03_calls.stack_from h _ _ _ _ _ _ (le_n h) S0) as S1.
 destruct (lin3xk6_cut.lean_bottomL d2 r2 l _ _ h m m _ ws (lin3x03_calls.callW n h FbN) R t c C
   (lin3x03_calls.call_visitsU n (2*DL+3) K (lin3x03_root.lim_call n m 0 lim0) (lin3x03_root.room_call n m 0 room0) h HU FbN m ltac:(clear;lia)) S1)
   as (x0 & T & post & c1 & Ex & Hu & Run1 & (_ & St) & Kp & HP & Vi & Ra & Li & Next).
 injection Ex as <-. symmetry in HP.
 pose proof (lin3i38_kept.keep_last d2 r2 (S x) _ m Hu Next) as CK.
 destruct (lin3x03_root.last_callC n m 0 HD K lim0 room0 d2 r2 FbN T post c1 _ _ HP Vi Ra Li CK EA St Kp) as (T1 & post1 & c2 & Run2 & Fr & Y & Kp2).
 rewrite (lin3i38_kept.rear_last d2 r2 (S x) _ m _ Hu) in Kp2.
 pose proof (proj2 Kp2) as W2. rewrite HP in W2.
 assert (Sv:lin3e716_iter.savedCount d2 r2 (S x) (x/2) (S m-S x)=lin3e659_bound.wideMarker d2 r2 m).
 { replace (S m-S x) with (S (m-S x)) by (clear - Hu;lia). cbn [lin3e716_iter.savedCount]. f_equal. clear - Hu. lia. }
 exists c2. split;[exact (progress_trans _ _ _ _ Run1 Run2)|].
 exists T1,post1. split;[exact Fr|]. split;[exact Y|].
 cbn [lin3f27_fold.rowsRuns]. unfold lin3xk6_link.leanRow. rewrite Sv. exact W2.
Qed.
End Call.
Definition midOrbitN0 n m j (lc lt:rowsT) (qs:list nat) (hc P:nat) (g:nat->Z) (x:nat) (ws:list lin3f27_fold.rowD) : Prop :=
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
 lin3xk6_cut.cutsN C (lin3i36_line.callG n) ((d2,amK)::rowsOf lc) h m m (d2,amK,x) ws.
Definition midOrbitN n m j lc lt qs hc P g x ws : Prop := midOrbitN0 n m j lc lt qs hc P g x ws /\ lin3ex6_mid.late n m hc lt qs.
Definition lineMidN n CR v0 j (x mm:nat) (RowsP:list lin3f27_fold.rowD->Prop) : Prop :=
 let ka:=level n in let z:=ka-7 in let T:=dP (profile ka (S z)) in let Cc:=Pnx T in
 let e:=lin3e226_space.exitSize n in let C:=Pnx (lin3e223_place.upperP ka) in let f:=lin3i25_sizes.farX e C (ka-4) in let M:=ka-6 in
 forall (FbN:N) kd v (c:Q*tape),
  c0 -[tm]->+ c ->
  2*rowP C (S (S M))+9<=2+v+f -> 2+v+f+5<=rowP C (S (S (S M))) ->
  lin3i41_tenf.irrTenF n (lin3e41_fin.d3K ka j j 0) (dscG ka) FbN M kd (2+v+f) c ->
  exists ws l P0 zn (R:list run) (c1:Q*tape) gs y g u s p,
   c -[tm]->+ c1 /\
   lin3x03_root.atRefusalV n CR v0 FbN [] (lin3xk6_link.leanRow (lin3e41_fin.d3K ka j j 0) (@lin3h22_values.amountAt true ka 0) x mm (rowsRuns ws (runsZ P0 zn R))) c1 /\ lin3i42_end.presentAll P0 l zn /\
   RowsP (ws++lin3i42_end.tieRows l zn) /\ liftP (length l) P0=T /\
   skipn (length l) zn=(gs++[lin3e525_tick.sixGap T],Some y,Some g)::lin3e572_start.singleton Cc u /\ length gs=5 /\
   Forall (lin3h100_zone.between T T) gs /\ lin3h100_zone.between T (2*T+6) y /\
   (lin3e105_skel.rN y=1 \/ lin3e105_skel.rN y=3) /\
   lin3e51_wakef.bchk (2*T+3) g=true /\ lin3h100_zone.between T (Pnx T) (g-lin3e51_wakef.bneed (2*T+3)) /\
   lin3e105_skel.rN (g-lin3e51_wakef.bneed (2*T+3))=3 /\
   lin3e739_pay.looseBand Cc (Z.to_N (u-lin3e227_upper.tollL Cc)) /\
   lin3e626_kind.suffix s p=den R 0inf /\ (forall one,s<>lin3e626_kind.Swept one) /\
   Cc+(2+v+f)<=p<=Cc+(2+v+f)+2.
(* rows three and on *)
Definition midRowsN (lt:rowsT) (qs:list nat) (ws wz:list lin3f27_fold.rowD) : Prop :=
 wz=ws++lin3v20_mid.tieC lt qs /\ exists t w,lin3i41_bridge.risenOver lt qs t w.
