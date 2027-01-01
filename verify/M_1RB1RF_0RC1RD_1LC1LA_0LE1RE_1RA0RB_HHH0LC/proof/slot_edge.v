(* One visit of a row, several visits, and a block of four: three visits and a call, which is one visit of the next row. The price of the
   call may be above the ceiling, up to what a call can cost. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require machine_rules merge_fee price_charge_at register_state root_free root_last_turn row_ascent row_order row_prefix row_price_bounds
 row_turns size_costs size_level slot_law visit_leave.
From L3 Require Import child_enter row_ledger row_table row_visit visit_step register_size.
Import ListNotations.
Import machine_rules row_ledger row_table visit_step visit_slot row_ascent row_price_bounds child_enter row_visit register_state merge_fee
 visit_threshold visit_leave size_level size_costs row_turns row_order root_last_turn row_prefix root_free.
Local Open Scope nat_scope.
(* One visit. The price need not be paid. *)
Theorem row_next d r h v t : ordinary d r h -> roomy (dP d) v -> onDate h v -> phaseR v<>3 ->
 goesUp (dP d) (rowIn d r h) (rowAt d r h v t) (rowAt d r (S h) (nextSlot (dP d) (rowPrice d r h) v) t) /\ roomy (dP d) (nextSlot (dP d) (rowPrice d r h) v).
Proof.
 intros (Pl & (Odd & Top) & Ch) Room D N. destruct v as [[G a] b]. pose proof (plain_size _ _ Pl) as R.
 destruct (slot_keeps (dP d) (rowPrice d r h) G a b R Room N (conj (price_nonneg d r h (proj1 Pl)) Top)) as (Now & Next).
 { intro A. apply Ch. unfold onDate in D. destruct a;[|destruct (A eq_refl)]. destruct b;[destruct (N eq_refl)|]. cbn [phaseR] in D.
   pose proof (Nat.div_mod_eq (h+1) 2). pose proof (Nat.div_mod_eq h 2). pose proof (Nat.mod_upper_bound h 2). lia. }
 split;[|exact Next]. unfold rowAt,rowIn. rewrite <-(next_count d r h (G,a,b) D),<-marker_zero. exact (row_step _ _ _ _ G a b t (row_scan d r h Pl Odd Top) Now).
Qed.
(* Several visits, up to the phase 3. *)
Theorem row_run d r h n v t : (forall i,h<=i<h+n -> ordinary d r i) -> roomy (dP d) v -> onDate h v -> phaseR v+n<=3 ->
 climbs (dP d) (rowIn d r) h n (rowAt d r h v t) (rowAt d r (h+n) (advanceFields d r h n v) t) /\ roomy (dP d) (advanceFields d r h n v).
Proof.
 intros F Room D. induction n as [|n IH];intro L;[rewrite Nat.add_0_r;exact (conj eq_refl Room)|].
 destruct (IH (fun i I=>F i ltac:(lia)) ltac:(lia)) as (Path & Now).
 destruct (row_next d r (h+n) (advanceFields d r h n v) t (F (h+n) ltac:(lia)) Now) as (Up & Next).
 - unfold onDate in *. rewrite phase_inc by lia. replace (h+n+(phaseR v+n)) with (h+phaseR v+n*2) by lia. rewrite Nat.Div0.mod_add. exact D.
 - rewrite phase_inc by lia. lia.
 - cbn [advanceFields]. rewrite (Nat.add_comm n h). split;[|exact Next]. replace (h+S n) with (S (h+n)) by lia. replace (S n) with (n+1) by lia.
   apply (climbs_join _ _ h n 1 _ _ _ Path). eexists. split;[exact Up|reflexivity].
Qed.
(* A paid row at an even date, with a fee and a word, sends its register over its end and keeps a bare gap. *)
Lemma row_exit d r h g gf : let P:=dP d in let x:=rowPrice d r h in
 h mod 2=0 -> rowPrefix d r h -> (p4 P<=Z.of_N g)%Z -> (3<=hitValue P x (Z.of_N g) /\ 4*hitValue P x (Z.of_N g)<=p4 (2*S P+2))%Z ->
 (22*Z.of_nat (Pnx P)+52<=thirdGap P gf /\ 2*thirdGap P gf<p4 (S (Pnx P)))%Z ->
 visit_leave.exits P (rowIn d r h) (rowAt d r h (sixGap P,Some g,Some gf) []) (visit_leave.turnStop (S (Pnx P))) (fun v=>rowAt d r (S h) (N.of_nat v,None,None) []).
Proof.
 intros P x H F Big Hit Room. destruct (ordinary_paid d r h h F (le_n _)) as (Pl & (Odd & Top) & _).
 assert (D:onDate h (sixGap P,Some g,Some gf)) by (unfold onDate;cbn [phaseR];rewrite (Nat.add_mod h 3 2),H by lia;reflexivity).
 pose proof (visit_leave.short_exit P _ _ _ g gf (plain_size _ _ Pl) (row_scan d r h Pl Odd Top) (proj2 (price_cap _ _ _ F)) Big Hit Room) as E.
 unfold rowAt,rowIn. rewrite <-(next_count d r h _ D),<-marker_zero. exact E.
Qed.
(* Four visits in a row: three that are paid, and a call, whose price may be above the ceiling. The child is sent whole up to `callable`,
   and the gap that comes back pays for the next three visits. *)
Definition fourCalls d r h := rowPrefix d r (h+2) /\ price_charge_at.callable (dP d) (rowPrice d r (h+3)).
Lemma paid_call d r U h : rowPrefix d r U -> h+3<=U -> fourCalls d r h.
Proof. intros R H. exact (conj (shorter d r U (h+2) R ltac:(lia)) (visit_slot.paid_calls d _ (proj2 (proj2 (shorter d r U (h+3) R H))))). Qed.
Lemma earlier_call d r u h : fourCalls d r u -> h<=u -> fourCalls d r h.
Proof. intros F H. destruct (Nat.eq_dec h u) as [->|N];[exact F|exact (paid_call d r (u+2) h (proj1 F) ltac:(lia))]. Qed.
Lemma call_rich d r h : fourCalls d r h -> rich (dP d) (keptAt d r h).
Proof. intros (Paid & Ch). exact (proj1 (proj1 (slot_law.row_gap d r h Paid Ch))). Qed.
Local Opaque rowPrice.
(* The value that a price leaves for the child, behind the fee of the two paid prices before it: the same bound k : n holds for both. *)
Lemma row_value d r i k n : let P:=dP d in let x:=rowPrice d r (S (S i)) in let y:=hitValue P x (Z.of_N (train_cost P (rowPrice d r i) (rowPrice d r (S i)))) in
 rowPrefix d r (S i) -> (0<k -> k*price_charge_at.chargeAt P x<=n*p4 P -> 3<=y /\ 8*k*y<n*p4 (2*S P+2))%Z.
Proof.
 intros P x y Paid K H. destruct (price_cap _ _ _ (shorter _ _ _ i Paid ltac:(lia))) as [X0 X1]. destruct (price_cap _ _ _ Paid) as [Y0 Y1]. fold P in X1,Y1.
 pose proof (plain_size _ _ (proj1 Paid)) as R. pose proof (row_order d r i (S (S i)) (proj1 (proj1 Paid)) ltac:(lia)) as O.
 unfold y. rewrite (train_price P _ _ (proj1 R) X0 Y0). exact (hit_range P _ _ x k n (proj1 R) (conj X0 O) Y0 ltac:(lia) K H).
Qed.
Lemma call_value d r h : fourCalls d r h -> slotReady (dP d) (rowPrice d r (h+3)) (feeAt d r h).
Proof.
 intros (Paid & Ch). replace (h+2) with (S (S h)) in Paid by lia. replace (h+3) with (S (S (S h))) in * by lia.
 destruct (row_value d r (S h) 15 352 Paid ltac:(lia) Ch) as (L & H). split;[exact L|unfold feeAt;lia].
Qed.
(* Three visits prepare the call, and the fourth passes the register on, whatever stands behind. *)
Theorem four_rows d r h G t : h mod 2=1 -> fourCalls d r h -> roomy (dP d) (G,None,None) ->
 exists s,climbs (dP d) (rowIn d r) h 3 (rowAt d r h (G,None,None) t) s /\
  carries (dP d) (rowIn d r (h+3)) s (sentAt d r h G) t (rowAt d r (h+4) (keptAt d r h,None,None)).
Proof.
 intros H Calls Room. pose proof Calls as (Paid & Ch). pose proof (fun u U=>ordinary_paid d r (h+2) u Paid U) as F. pose proof (proj1 Paid) as Pl.
 assert (D:onDate h (G,None,None)) by (unfold onDate;cbn [phaseR];rewrite Nat.add_0_r;exact H).
 destruct (row_run d r h 1 (G,None,None) [] (fun i I=>F i ltac:(lia)) Room D (le_S _ _ (le_S _ _ (le_n _)))) as (_ & W).
 pose proof (word_room _ _ _ (plain_size _ _ Pl) W (visit_slot.paid_calls d _ (proj2 (proj2 (shorter _ _ _ (S h) Paid ltac:(lia)))))) as B.
 destruct (row_run d r h 3 (G,None,None) t (fun i I=>F i ltac:(lia)) Room D (le_n _)) as (Path & _ & Fee).
 eexists. split;[exact Path|]. change (p4 (dP d)<=Z.of_N (feeAt d r h))%Z in Fee.
 destruct (ordinary_call d r (h+3) Pl (proj1 (proj2 Paid)) Ch) as (_ & (Odd & Top) & _). pose proof (call_value d r h Calls) as L.
 assert (E:onDate (h+3) (sixGap (dP d),Some (feeAt d r h),Some 0%N)) by (unfold onDate;cbn [phaseR];replace (h+3+3) with (h+3*2) by lia;rewrite Nat.Div0.mod_add;exact H).
 unfold rowAt at 2,rowIn. replace (h+4) with (S (h+3)) by lia. rewrite <-(next_count d r (h+3) _ E),<-marker_zero.
 exact (visit_leave.ready_carries _ _ _ _ _ _ t (conj (row_scan d r (h+3) Pl Odd Top) (conj Ch (conj Fee (conj L B))))).
Qed.
Theorem route_four d r h G t v : h mod 2=1 -> fourCalls d r h -> roomy (dP d) (G,None,None) ->
 goesUp (Pnx (dP d)) (sentAt d r h G) t v ->
 climbs (dP d) (rowIn d r) h 4 (rowAt d r h (G,None,None) t) (rowAt d r (h+4) (keptAt d r h,None,None) v).
Proof.
 intros H F Room V. destruct (four_rows d r h G t H F Room) as (s & W & Pass). apply (climbs_join _ _ h 3 1 _ _ _ W).
 eexists. split;[intro T;exact (visit_leave.parent_turn (w:=v) Pass (V T))|reflexivity].
Qed.
Local Open Scope Z_scope.
(* What a block sends up is the law of the link at the first price of the block before. *)
Theorem send_exact d r h : rowPrefix d r (localDate (S h)+2) -> rowSend d r h=linkAt (dlam d) (dkap d) (dP d) (rowPrice d r (localDate h)).
Proof.
 intro Paid. pose proof (plain_size _ _ (proj1 Paid)) as R. pose proof (fun u U=>price_cap _ _ _ (shorter _ _ _ u Paid U)) as Q.
 pose proof (call_rich d r (localDate h) (paid_call d r (localDate (S h)+2) (localDate h) Paid ltac:(unfold localDate;lia))) as Rich.
 destruct (block_prices d r h) as (E1 & E2 & E3 & E4). destruct (block_prices d r (S h)) as (K1 & K2 & K3 & _).
 assert (C:forall u,(S (S u)<=localDate (S h)+2)%nat -> Z.of_N (feeAt d r u)=hitCost (dP d) (rowPrice d r (S u)) (rowPrice d r (S (S u))))
  by (intros u U;apply (train_price _ _ _ (proj1 R));apply Q;lia).
 pose proof (C (localDate h) ltac:(unfold localDate;lia)) as C1. pose proof (C (localDate (S h)) ltac:(lia)) as C2.
 pose proof (Q (localDate (S h)) ltac:(lia)) as B0. pose proof (Q (S (localDate (S h))) ltac:(lia)) as B1.
 unfold rowSend,sentAt,savedAt,rowGap,keptAt in *.
 rewrite K1,E4 in B1. rewrite K1,K2,E4 in C2. rewrite E1,E2 in C1. rewrite E3 in Rich. rewrite K3,K1,E3,E4 in *.
 exact (block_sends _ _ _ _ _ _ C1 C2 R Rich (proj1 B0) ltac:(lia)).
Qed.
Theorem stream_law d r h : rowPrefix d r (localDate (S h)+2) -> rowSend d r h=childClock d r h.
Proof.
 induction h as [|h IH];intro F;[reflexivity|]. pose proof (shorter _ _ _ (localDate (S h)+2) F ltac:(unfold localDate;lia)) as F1.
 change (childClock d r (S h)) with (sendNext d (childClock d r h)). rewrite <-(IH F1),!send_exact by assumption.
 rewrite (proj2 (proj2 (proj2 (block_prices d r h)))). apply link_next.
Qed.
(* The first two blocks of a row fix the opening amount of the next row. *)
Lemma start_mass d r : rowPrefix d r 11 -> upMass d (rowSend d r 0)=childWeight (dP d) (dlam d) (capital d r).
Proof.
 intro R. rewrite (send_exact d r 0 R). unfold upMass. rewrite link_mass.
 change (rowPrice d r (localDate 0)) with (passAt (dlam d) (dkap d) r 5 2). pose proof (proj2 (proj1 (proj1 (proj1 R)))) as L.
 unfold childWeight,factor. rewrite pass_mass.
 change (Z.of_nat 2) with 2. change (Z.of_nat (5-2)) with 3. unfold capital. ring.
Qed.
Local Open Scope nat_scope.
Lemma frame_parent d r h t : fourCalls d r (localDate (S h)) ->
 exists s,climbs (dP d) (rowIn d r) (localDate (S h)) 3 (rowAt d r (localDate (S h)) (rowGap d r h,None,None) t) s /\
  carries (dP d) (rowIn d r (localDate (S h)+3)) s (childClock d r h) t (rowAt d r (localDate (S (S h))) (rowGap d r (S h),None,None)).
Proof.
 intro F. assert (Odd:localDate (S h) mod 2=1) by (unfold localDate;symmetry;apply (Nat.mod_unique _ _ (4+2*h));lia).
 rewrite <-(stream_law d r h (proj1 F)). replace (localDate (S (S h))) with (localDate (S h)+4) by (unfold localDate;lia).
 exact (four_rows d r _ _ t Odd F (bare_roomy _ _ (plain_size _ _ (proj1 (proj1 F))) (call_rich _ _ _ (earlier_call d r (localDate (S h)) (localDate h) F ltac:(unfold localDate;lia))))).
Qed.
(* The next row as its parent sees it: its tape X stands behind the parent, which has made the call j and is at its next block. *)
Definition overV (A:visitState) d r : visitState := fun X j c =>
 A (tapeZ (dP d) (rowAt d r (localDate (S j)) (rowGap d r j,None,None) []) X) (localDate (S j)) c.
Section Parent.
Variables (d:ldat) (r:Z) (m M:nat).
Local Notation P := (dP d).
Local Notation f := (rowIn d r).
Local Notation C := (Pnx P).
Local Notation g := (childClock d r).
Hypotheses (Fund:fourCalls d r (localDate m)) (Late:localDate (S m)<=M).
(* One visit to the upper row takes four of the lower one. Three only
   prepare. The fourth carries the token t up, and what it leaves is the
   upper row at its next date. The opening and the return both use this. *)
Lemma to_fourth B R j t c : visits P f M B -> j<m -> overV B d r (tapeZ C t R) j c ->
 exists w mid,c -[tm]->* mid /\ B (tapeZ P w R) (localDate (S j)+3) mid /\ localDate (S j)+3<M /\ S (localDate (S j)+3)=localDate (S (S j)) /\
 visit_leave.carries P (f (localDate (S j)+3)) w (g j) t (rowAt d r (localDate (S (S j))) (rowGap d r (S j),None,None)).
Proof.
 intros Flat J Start. destruct (frame_parent d r j t (earlier_call d r (localDate m) (localDate (S j)) Fund ltac:(unfold localDate;lia))) as (w & Three & Pass).
 destruct (run_climb Flat Three Start ltac:(unfold localDate in *;lia)) as (mid & Run & Ready).
 exists w,mid. split;[exact Run|]. split;[exact Ready|]. split;[unfold localDate in *;lia|]. split;[unfold localDate;lia|exact Pass].
Qed.
Theorem parent_service B : serves P f M B -> serves C g m (overV B d r).
Proof.
 intros (Walk & Pay). split.
 - intros j X c Y J Start Up. destruct (to_fourth B X j [] c Walk J Start) as (w & mid & Run & Ready & Time & E & Pass).
   destruct (Walk _ _ _ _ Time Ready (visit_leave.parent_turn (w:=[]) Pass Up)) as (dst & Move & End). rewrite E in End.
   exists dst. exact (conj (evstep_progress_trans _ _ _ _ Run Move) End).
 - intros R D Ans j t J next c Ask Start. destruct (to_fourth B R j t c Walk J Start) as (w & mid & Run & Ready & Time & E & Pass).
   destruct (Pay R D Ans _ w Time _ _ (visit_leave.carry_exit Pass Ask) Ready) as (T & v & dst & Good & Move & End). rewrite E in End.
   exists T,v,dst. exact (conj Good (conj (evstep_progress_trans _ _ _ _ Run Move) End)).
Qed.
End Parent.
