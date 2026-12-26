From BusyCoq Require Individual62.
From L3 Require lin3e221_loop lin3e257_measured lin3e259_index lin3e395_band lin3e664_solid lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h90_root lin3h92_meter lin3v20_lfour lin3w09_root lin3x03_mid lin3x03_root lin3x07_cross lin3x07_short lin3x07_site lin3x08_ready lin3x08_root lin3x08_tick.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3h05_origin lin3h15_e504_hist.
Import ListNotations.
From L3 Require Import lin3h17_e546_gate.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Local Notation rootReady := lin3x08_ready.rootReady.
Local Notation cutDate := lin3x03_mid.cutDate.
Local Notation cutRow := lin3x03_mid.cutRow.
Theorem root_ready n m t0 : t0<=3 -> 7<=level n -> level n<=16*m+43 ->
 (forall Q,Q<cutDate m t0 -> @lin3h17_e546_gate.rootLimit true (level n) Q) ->
 (forall Q,Q<cutDate m t0 -> lin3h05_origin.roomAtO true n Q) ->
 rootReady n (cutDate m t0) -> lin3w09_root.rootPart n m (cutDate m t0) (cutRow n m t0).
Proof.
 intros T0 K HD Lim Room RR FbN ws X c (T1 & post1 & Fr & Y & W2).
 destruct (lin3x03_root.root_quietC n m t0 T0 HD K Lim Room FbN T1 post1 c Y Fr) as (c3 & Run3 & (Far & O & _ & So)).
 assert (I0:lin3e664_solid.intact (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) (cutDate m t0) (lin3e259_index.markerAt 2 (cutDate m t0))).
 { unfold lin3e664_solid.intact. rewrite lin3h90_root.bottom_writesL;[exact So|clear - K;lia|unfold lin3x03_mid.cutDate;clear;lia]. }
 destruct (lin3x08_root.ready_refusal n (cutDate m t0) (cutRow n m t0) K RR FbN T1 post1 c3 ws X ltac:(unfold lin3x03_mid.cutDate;clear;lia)
   O I0 Far W2) as (dst & Run4 & At).
 exists dst. split;[exact (evstep_trans _ _ _ _ Run3 Run4)|exact At].
Qed.
Definition occupiedAt n m : Prop :=
 (forall Q,Q<4*m+13 -> @lin3h17_e546_gate.rootLimit true (level n) Q) /\ ~ @lin3h17_e546_gate.rootLimit true (level n) (4*m+13) /\
 lin3x08_tick.occupiedL true (level n) (4*m+13) /\
 4*m+14<lin3h92_meter.lastTurnL (level n).
Lemma date_one m : 2*(2*m+4+2)+1=4*m+13. Proof. clear. lia. Qed.
Lemma date_two m : cutDate m 2=S (4*m+13). Proof. unfold lin3x03_mid.cutDate. clear. lia. Qed.
Lemma odd_one m : (4*m+13) mod 2=1.
Proof. replace (4*m+13) with (1+(2*m+6)*2) by (clear;lia). rewrite Nat.Div0.mod_add. reflexivity. Qed.
Theorem root_occupied n m : 7<=level n -> level n<=16*m+43 -> occupiedAt n m ->
 (forall Q,Q<4*m+13 -> lin3h05_origin.roomAtO true n Q) ->
 lin3w09_root.rootPart n m (cutDate m 2) (cutRow n m 2).
Proof.
 intros K HD (Lim & Over & Pr & Late) Room FbN ws X c (T1 & post1 & Fr & Y & W2).
 destruct (lin3x08_root.occ_refusal n m K HD) with (FbN:=FbN) (T:=T1) (post:=post1) (c:=c) (ws:=ws) (X:=X) as (dst & Run & At).
 - rewrite date_one. exact Lim.
 - rewrite date_one. exact Room.
 - rewrite date_one. exact Over.
 - rewrite date_one. exact Pr.
 - rewrite date_one. replace (S (4*m+13)) with (4*m+14) by (clear;lia). exact Late.
 - exact Y.
 - exact Fr.
 - exact W2.
 - exists dst. split;[exact (progress_evstep _ _ _ Run)|exact At].
Qed.
Lemma occupied_ready n m : 7<=level n -> occupiedAt n m -> rootReady n (cutDate m 2).
Proof.
 intros K (Lim & Over & _ & Late). rewrite date_two. apply (lin3x08_ready.ready_after n (4*m+13) K).
 - split;[exact Lim|exact Over].
 - exact (odd_one m).
 - replace (S (4*m+13)) with (4*m+14) by (clear;lia). exact Late.
Qed.
Theorem stop_fourR n CR v : level n mod 4=1 -> 9<=level n -> rootReady n CR -> lin3v20_lfour.fourBand n ->
 lin3x07_site.lineStopV n CR v (wid n) (S (lin3h92_meter.lastTurnL (level n))) lin3f27_link.F1 (lin3v20_lfour.qeFour n).
Proof.
 intros Irr K RR B. assert (K7:7<=level n) by (clear - K;lia).
 exact (lin3x08_ready.stop_passR n CR v _ lin3f27_link.F1 _ K7 RR (lin3x07_cross.pass_fourF n Irr K (lin3x08_ready.ready_gate n CR RR) B)).
Qed.
Theorem stop_shortR n CR v s : level n=4*s+5 -> Nat.even s=true -> 9<=level n -> rootReady n CR -> lin3x07_short.twoShort n ->
 lin3x07_site.lineStopV n CR v (wid n) (S (lin3h92_meter.lastTurnL (level n))) lin3f27_link.F1 (lin3x07_short.qeShort n).
Proof.
 intros EL Od K RR B. assert (K7:7<=level n) by (clear - K;lia).
 assert (Irr:level n mod 4=1) by (rewrite EL;replace (4*s+5) with (1+(s+1)*4) by (clear;lia);rewrite Nat.Div0.mod_add;reflexivity).
 refine (lin3x08_ready.stop_passR n CR v _ lin3f27_link.F1 _ K7 RR (lin3x07_short.pass_shortF n Irr K (lin3x08_ready.ready_gate n CR RR) B _)).
 rewrite (lin3x07_short.turns_two_even n s EL K). exact Od.
Qed.
