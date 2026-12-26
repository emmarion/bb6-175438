(* lin3xg2_call: the stack as one fact (endsCall), how a cut lowest row gives it (ends_call), and the orbit record midOrbitG *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_budget lin3e267_law lin3e272_lift lin3e34_tr lin3e41_fin lin3e41_tow lin3e525_tick lin3e570_ready lin3e570_row lin3e570_slots lin3e584_row lin3e630_seed lin3e716_iter lin3e739_lower lin3e739_pay lin3f27_fold lin3h05_origin lin3h07_young lin3h15_e504_class lin3h15_e504_hist lin3h16_e507_seq lin3h17_e512_turn lin3h17_e546_gate lin3h18_cycle lin3h18_touch lin3h22_values lin3h42_rect lin3h50_bridge lin3h53_stack lin3i25_sizes lin3i27_grow lin3i31_cert lin3i31_tower lin3i34_ten lin3i35_chain lin3i36_line lin3i36_visit lin3i37_bridge lin3i37_inst lin3i38_kept lin3i38_root lin3i41_eleven lin3i41_zone lin3r_rules lin3v20_mid lin3w09_cut lin3x03_calls lin3x03_mid lin3x03_root lin3x03_v_i41_tenc.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3h05_origin lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e525_tick lin3h17_e512_turn lin3h17_e546_gate lin3h18_touch lin3h18_cycle lin3h22_values.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h42_rect.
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
From L3 Require Import lin3v20_mid.
From L3 Require lin3w09_root lin3xg2_row lin3e565_seed lin3e570_ready.
Local Notation runsZ := lin3e20_zone.runsZ.
(* INTERFACE, tape side, the whole stack.  endsCall: a stack l standing at index h reaches the end of the child call with the ledger word ws.
   This one fact is all the layers above (mid orbit, step, every way into the step) read of the rows. *)
Definition endsCall (n m:nat) (l:list (ldat*Z)) (h:nat) (ws:list lin3f27_fold.rowD) : Prop :=
 forall (FbN:N) (R:list run) (t:list lev) (c:Q*tape), stackV (callV n FbN) l R h t c ->
 exists dst, c -[tm]->+ dst /\ lin3w09_root.callEnd n m FbN (lin3i38_root.bump ws) (runsZ (lin3i38_kept.topP (Pnx (upperP (level n))) l) t R) dst.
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
Theorem ends_call d2 r2 i l h h1 q ws :
 Pnx up=dP d2 -> (forall v,v<m -> lin3i36_line.callG n v=rowIn d2 r2 v) -> lin3xg2_row.rowGate d2 r2 h1 -> lin3xg2_row.cutFit d2 r2 i h1 q m ->
 lin3xg2_row.rowsPass (Pnx (dP d2)) (lin3e570_ready.childClock d2 r2) l h h1 h1 ws ->
 callAmount ka DL (rfd (DL-2))=rowIn d2 r2 m -> ka<=16*h+43 ->
 endsCall n m ((d2,r2)::l) h ((d2,r2,lin3e565_seed.thirdDate h1+q,m,lin3i38_kept.cutFields d2 r2 h1 q)::ws).
Proof.
 intros HP Eg Ga Fit Up EA HU FbN R t c S0. pose proof Fit as (_ & (Vi & _ & Ra & Li & _) & Hu & _).
 pose proof (lin3x03_calls.stack_from h _ _ _ _ _ _ (le_n h) S0) as S1.
 destruct (lin3xg2_row.bottom_cut d2 r2 i l _ _ h h1 q m ws (lin3x03_calls.callW n h FbN) R t c HP Eg Ga Fit Up
   (lin3x03_calls.call_visitsU n (2*DL+3) K (lin3x03_root.lim_call n m 0 lim0) (lin3x03_root.room_call n m 0 room0) h HU FbN m ltac:(clear;lia)) S1)
   as (T & post & c1 & Run1 & (_ & St) & Kp & Next).
 symmetry in HP. revert Hu Kp Next. generalize (lin3e565_seed.thirdDate h1+q). intros u Hu Kp Next.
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
Definition midOrbitG n m j (lc lt:rowsT) (qs:list nat) (hc P:nat) (g:nat->Z) (ws:list lin3f27_fold.rowD) : Prop :=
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
 endsCall n m ((d2,amK)::rowsOf lc) h ws.
