(* What a stop says and the way back for each kind of level; how a price that is not paid turns in the gap of its slot. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require landing_residue level_kind level_number margin_range price_charge_at price_register register_jump register_residue register_state
 root_date_index route_form row_ascent row_gaps row_order row_tenth row_toll row_turns size_costs size_level slot_two_words strip_head strip_search
 tape_walk trail_end visit_landing machine_rules sweep_tape train_left turn_half.
From L3 Require Import child_enter margin_law row_table row_visit size_row slot_clear strip_drop strip_row strip_visit token_balance visit_step.
Import ListNotations.

Module stop_opening.
Import row_order row_table level_number row_turns pair_place route_form trail_end root_date_index strip_head.
Local Open Scope nat_scope.
(* P/2+8 beyond twice the contact size, for the root's width P. *)
Definition baseH k D := 2*D+4*size_level.P0K k+16.
Local Opaque wideMarker upperP lastTurnO.
(* A pair farther down the trail takes one turn away. That turn
   costs PK+3, exactly the width restored by the pair. Thus every
   short stop leaves in the same two cells. *)
(* The register's width is measured at the first pair. At either
   origin the first pair determines the reference width. *)
Definition widthAt {c o m} (RT:Route c o m) q :=
 exitW RT (turnsLeftO o m (pairsO o q)) (countO o (S (S q))).
Definition passAt {c o m} (RT:Route c o m) q : Prop :=
 forall rear src,root_turn.beforeShiftO o m q rear src -> reaches c m (leavesAt c m (widthAt RT q)) rear src.
(* The four kinds of level, with the head digit of the register that comes back. *)
Definition kindOf (c o:bool) k : Prop :=
 if c then (if o then k mod 4=1 else k mod 4=2 \/ k mod 4=3) else o=false /\ k mod 4=0.
Theorem route_of c o n : kindOf c o (level n) -> inhabited (Route c o (S n)).
Proof.
 destruct c;[destruct o;[intro M1|intros [M2|M3]]|intros [-> M0]].
 - destruct (level_kind.left_count true n 1 M1) as (Ew & One). exact (inhabits (route_even true (S n) Ew One)).
 - destruct (level_kind.left_count false n 2 M2) as (Ew & Tw). exact (inhabits (route_odd (S n) Ew Tw)).
 - destruct (level_kind.left_count false n 3 M3) as (Ew & Tw). exact (inhabits (route_even false (S n) Ew Tw)).
 - destruct (level_kind.left_count false n 0 M0) as (Ew & One). exact (inhabits (kid_at (S n) Ew One)).
Qed.
Local Transparent wideMarker upperP lastTurnO.
Local Opaque rootDateO.
Local Opaque upperP.
Local Open Scope Z_scope.
End stop_opening.

Module strip_scan.
Import row_visit register_jump strip_head strip_search strip_table strip_row row_table row_order visit_step price_register row_toll.
Local Open Scope Z_scope.
Local Notation rN := register_residue.rN.
Local Opaque LpN.
Local Open Scope nat_scope.
Import row_gaps slot_two_words strip_drop.
(* A register that turns at the price x in the slot v leaves there a list that the next register can read: gaps of six blanks and more, and the digits of its turn.
   However it turns, it adds P + 3 cells. The row reads from this a range for the size, a pair of the root the exact turn at which its trail ends. *)
Definition stops P x (v:visit_slot.slot) := exists m l,
 (forall R,row_ascent.turnsTo P x (visit_bill.slotTape P v R) (tapeOf (Mark m::l) R)) /\ slotAfter P v 1 m l.
(* A register that fell has left the labels of the fall as markers. What its turn at the last size makes of the rest, a marker e and the list l,
   is the only thing left to say. *)
Theorem fell_stops P h j x ws n T v g b e l : let q:=fallSize P j n in
 j<=P -> fell P h j x ws n T v -> falls P j x ws n T v ->
 (forall r,follows P false r (Mark e::l)) -> wordsOf l<=1 -> cellsOf l=q+n+4+oldCells P b ->
 (forall R,row_ascent.turnsTo q (priceOf q T) (tapeA n (Some g) (tapeB P b R)) (trailR [e] (tapeOf l R))) -> stops P x (sixGap P,Some g,b).
Proof.
 intros q J (Len & (N & _) & All) Run Next One Size Turn.
 unfold falls in Run. fold q in Run. set (gs:=gapsOf (ws++[v])) in *.
 assert (Up:P<=Pnx P) by (unfold Pnx;lia). pose proof (Forall_impl _ (fun g=>margin_range.ranged_up P (Pnx P) g Up) All) as Fit.
 assert (Lw:length gs=S j) by (unfold gs,gapsOf;rewrite length_map,length_app;cbn [length];lia).
 clearbody gs. destruct gs as [|m ms];[discriminate Lw|]. injection Lw as Lw. exists m,(marksOf ms++Mark e::l). split;[|split].
 - intro R. rewrite slot_tape. refine (row_ascent.passes_turn (gs:=m::ms) _ (Turn R)). change (visit_bill.slotTape P (sixGap P,Some g,b) R) with (tapeZ P [([sixGap P],Some g,b)] R).
   exact (Run _).
 - split;[exact (Forall_inv Fit)|]. split;[|rewrite wordsOf_app,wordsOf_marks;exact One].
   destruct ms as [|a ms];[exact (Next _)|].
   apply (follows_marks P false _ (margin_law.endRes 0 (a::ms)));[discriminate|exact (Forall_inv_tail Fit)|discriminate|reflexivity|exact (Next _)].
 - rewrite cellsOf_app,cellsOf_marks. change (cellsOf (Mark _::l)) with (1+cellsOf l). unfold q in Size. destruct b;cbn in Size |- *;lia.
Qed.
(* On a strip the register ends as the shorter child, with a token of last digit 0. The word behind it has 2 P + 2 - j cells. *)
Theorem strip_stops P h j x ws n T v g b : size_row.RegA P -> h+j<P -> digits P h (lowStart P x) ->
 onStrip P j x -> fell P h j x ws n T v -> falls P j x ws n T v -> oldAt P (rN g) b ->
 let q:=fallSize P j n in let rest:=Z.to_N (Z.of_N g-4-shortCost q n T) in (4+shortCost q n T<=Z.of_N g)%Z ->
 (forall side,strip_visit.room_side side P (q+n+2) rest (rN g) \/ j=0 /\ b<>None /\ strip_visit.rungB side P rest) -> stops P x (sixGap P,Some g,b).
Proof.
 intros RA J W On Fell Run Old q rest Fee Ready. pose proof (proj1 (proj1 RA)) as Big. pose proof Fell as (_ & (N & _ & Ng & Rs & _ & T4) & _). fold q in Rs. assert (Q:q+n=2*P-j) by (unfold q;lia).
 pose proof (short_after J W On Fell) as Leave. fold q in Leave.
 destruct (visit_landing.leaves_walk _ _ _ _ g rest Leave ltac:(unfold rest;unfold shortCost in *;lia)) as (Tok & Go).
 replace (shortE n T+_+_+12)%Z with (shortToken n T) in Tok,Go by ring.
 destruct (strip_visit_numbers.strip_value P h x j ws n T v (proj1 RA) J On Fell) as (_ & E1 & E2 & _).
 destruct (strip_visit_numbers.strip_token P n T (proj1 RA) ltac:(lia) ltac:(unfold strip_head.marginSize in Ng;lia) T4 (conj E1 E2)) as (T0 & Tk).
 apply (fell_stops P h j x ws n T v g b (Z.to_N (shortToken n T-2)) [Fall P (q+n+2) rest b] ltac:(lia) Fell Run);fold q.
 - intro r. apply (follows_fall P [_] _ _ b (rN g));[lia|constructor;[exact Tk|constructor]|intro c;exact T0|lia|exact Old|].
   intro side. destruct (Ready side) as [R|(Z0 & R)];[left;exact R|right;split;[lia|exact R]].
 - cbn. lia.
 - cbn. lia.
 - intro R. apply row_ascent.turn_at. intros X L c C. cbn [tapeOf fold_right objTape].
   replace (S (q+n+2)) with (q+n+3) by lia. replace (Z.to_N (shortToken n T-2)+2)%N with (Z.to_N (shortToken n T)) by lia.
   pose proof (brings_fresh (P:=q) (r:=priceOf q T) ltac:(lia) ltac:(lia) C) as First. rewrite fresh_price in First. exact (evstep_progress_trans _ _ _ _ First (Go L [X] _)).
Qed.
Local Open Scope nat_scope.
Local Transparent valueAt.
(* What a row brings to the turn of its last price. Above AP this asks only for x <= 9 X: the last digits keep x from the values just above AP, for which there is no landing at size P - 1 (high_land). *)
Section Any.
Variables (d:ldat) (r:Z) (u:nat).
Local Notation P := (dP d).
Local Notation h := (u/2).
Local Notation x := (valueAt d r u h).
Hypothesis V : viable d r.
Hypothesis Top : (x<tollL P)%Z.
Lemma mark_half : wideMarker d r u=h.
Proof.
 destruct (row_turns.boundary_spec (fun i=>(valueAt d r u i<=?price_register.AP P)%Z) h) as (M & [E|E] & _);fold (wideMarker d r u) in M,E;[exact E|].
 apply Z.leb_gt in E. destruct (Nat.eq_dec (wideMarker d r u) h) as [N|N];[exact N|].
 pose proof (before_toll d r u h V (mass_gain.half_le u) Top (wideMarker d r u) ltac:(lia)). lia.
Qed.
End Any.
(* A price up to 9 X lands in the slot at size P or P - 1: above AP it misses the toll by more than 1.6 X, and the size P - 1 asks for 0.7 X. *)
Lemma contact_at P h x : size_costs.RegSz P -> (x mod 2=1)%Z -> strip_search.digits P h (strip_search.lowStart P x) -> (6<=x<=9*p4 P)%Z ->
 exists far,contactAt far P x /\ if far then (AP P<x)%Z else (x<=AP P)%Z.
Proof.
 intros R O C X. destruct (Z_lt_ge_dec (AP P) x) as [L|L];[exists true|exists false];(split;[|lia]);(split;[exact R|split;[lia|]]).
 - pose proof (proj1 R) as Big. pose proof (size_costs.A_big P R). pose proof (register_size.LpN_Z (P-1)) as E. replace (S (P-1)) with P in E by lia.
   destruct (row_toll.aligned_drop P h (P-1) x R O ltac:(pose proof (proj1 C);lia) (proj2 C)
     ltac:(pose proof (row_tenth.toll_form P R);change (landing_residue.UKg P) with (price_register.tollL P);unfold landing_residue.startBand;lia) L) as (J & (_ & Kp) & Ld).
   replace (row_toll.fall P x) with (P-1) in Ld by lia. exact Ld.
 - split;[lia|split;[exact O|lia]].
Qed.
End strip_scan.

Module strip_slot.
Import row_visit strip_head strip_table strip_search List price_charge_at register_jump size_costs strip_drop visit_step
 token_balance strip_row row_table row_turns row_order.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
(* Above every strip the register dies after P - f drops, and leaves its train in front of the rest of the old one. *)
(* What the register keeps past its train is N = -T - 8 LpN q - 6, and 15 N + 50 = 4^t (15 A - 512 X) - 8*4^(P-t) for t = P - n. By the last digits of
   the price this is not near 0 (slot_clear_numbers.borders). N is not far below 0 either, for T < 0. *)
Theorem deep_numbers P f h x ws n T v : let q:=fallSize P (P-f) n in slot_clear_numbers.adicAt P f x -> size_costs.RegSz P -> x<=9*p4 P -> fell P h (P-f) x ws n T v ->
 (f+1<=n)%nat /\ p4 f<= -T-8*Z.of_N (LpN q)-6<=64*p4 P /\ (-T-8*Z.of_N (LpN q)-6) mod 4=2.
Proof.
 intros q Ad R X9 (_ & St & _). assert (Q:q=fallSize P (P-f) n) by reflexivity. clearbody q. pose proof St as (N & (_ & _ & E) & Ng & _ & Ed & T4).
 destruct (slot_clear_numbers.borders P f x Ad) as (W & Wb & Far). destruct Ad as (((_ & Fl1 & Fl2) & Sq) & _).
 pose proof (proj1 R) as P0.
 assert (Fl3:(2*f<=P)%nat) by lia. assert (Qe:(q+n=P+f)%nat) by lia.
 pose proof (A_big P R) as Bg.

 pose proof (four_pos f) as H0. pose proof (compare_p4 f P ltac:(lia)) as Hf.
 pose proof (register_size.L_A q) as Lq.
 assert (Deep:p4 f<= -T-8*Z.of_N (LpN q)-6).
 { pose proof (raise_closed (P-f)%nat P ltac:(lia)) as A. replace (S P-(P-f))%nat with (S f) in A by (clear - Fl3;lia). rewrite !fourS in A.
   specialize (Far (P-n)%nat n). replace (f+(P-n))%nat with q in Far by (clear - Qe N;lia).
   assert (Sc:p4 q=p4 (P-n)*p4 f) by (rewrite <-p4plus;f_equal;clear - Qe N;lia). pose proof (four_pos (P-n)) as Tp.
   set (e:=4*W-180*Z.of_nat P-240). assert (Eb:0<=e<=p4 f) by (unfold e;clear - Wb Sq P0;lia).
   assert (Te:0<=p4 (P-n)*e<=p4 q) by (rewrite Sc;split;[apply Z.mul_nonneg_nonneg|apply Z.mul_le_mono_nonneg_l];clear - Eb Tp;lia).
   assert (Eq:15*T-8*p4 n= -4*(p4 (P-n)*(15*x+W-128*p4 P))+p4 (P-n)*e-160*p4 q).
   { rewrite E,Sc. replace (15*(lowStart P x+raise P (P-f))-8*p4 P) with (-4*(15*x+W-128*p4 P)+e-160*p4 f) by (unfold e,lowStart,chargeAt;clear - A;lia). ring. }
   unfold marginSize in Ng. pose proof (compare_p4 f q ltac:(clear - Qe N;lia)). clear - Eq Lq Ng Te Far H H0. lia. }
 assert (Nl:(f+1<=n)%nat).
 { destruct Ed as [->|Ed];[lia|]. rewrite fourS in Ed. destruct (le_lt_dec (f+1) n) as [Y|Y];[exact Y|exfalso].
   assert (Mn:p4 (S n)<=p4 q) by (apply compare_p4;lia). rewrite fourS in Mn. lia. }
 split;[exact Nl|]. split;[split;[exact Deep|]|].
 - destruct Ed as [->|Ed].
   + replace (P-P)%nat with 0%nat in E by (clear - Nl;lia). change (p4 0) with 1 in E. pose proof (raise_nonneg (P-f)%nat P) as Rn. unfold lowStart,chargeAt in E. lia.
   + rewrite fourS in Ed. pose proof (compare_p4 n P ltac:(clear - N;lia)). lia.
 - clear - T4. lia.
Qed.
Local Open Scope nat_scope.
Local Notation rN := register_residue.rN.
Local Notation sixGap := visit_step.sixGap.
Local Opaque tollL LpN.
Import machine_rules sweep_tape row_gaps train_left tape_walk slot_two_words.
(* Beyond all strips the register falls as a whole train of its own size after P - f drops: its token is a six-gap of last digit 2, and behind it
   stand this train, a gap of last digit 2, and what is left of the old train with the fee. *)
Theorem train_stops P f h x ws n T v g b : slot_clear_numbers.adicAt P f x -> size_costs.RegSz P -> (x<=9*p4 P)%Z -> fell P h (P-f) x ws n T v ->
 falls P (P-f) x ws n T v -> margin_range.ranged (Pnx P) g -> oldAt P (rN g) b -> strip_scan.stops P x (sixGap P,Some g,b).
Proof.
 intros Ad Rg X9 Fell Run Fee Old. destruct (proj1 Ad) as ((F0 & F1 & F2) & _). destruct (deep_numbers P f h x ws n T v Ad Rg X9 Fell) as (N & Rb & Rm). pose proof Fell as (_ & (N1 & _) & _).
 clear Ad Rg X9.
 set (q:=fallSize P (P-f) n) in *. assert (Qe:q+n=P+f) by (unfold q;lia). set (r0:=Z.to_N (-T-8*Z.of_N (LpN q)-6)).
 pose proof (register_size.compare_p4 P (Pnx P) ltac:(unfold Pnx;lia)) as Up. pose proof (four_pos f) as H1.
 assert (R0:margin_range.ranged (Pnx P) r0) by (unfold margin_range.ranged,r0;pose proof (compare_p4 2 f ltac:(lia)) as F4;change (p4 2) with 16%Z in F4;lia).
 assert (R2:rN r0=2) by (unfold r0,register_residue.rN;change 4%N with (Z.to_N 4);rewrite <-Z2N.inj_mod by lia;rewrite Rm;reflexivity).
 assert (Whole:(0<= -T-8*Z.of_N (LpN q)-6)%Z) by (clear - Rb H1;lia). assert (Q:(S f<=S q /\ q<=P) /\ 1<=q<=2*P /\ 1<=n<=P /\ f+1<=n) by (clear - Qe N N1 F1 F2;lia). destruct Q as (Q1 & Q3 & Q4 & Q5).
 assert (P1:128<=P) by (clear - F0;lia). clear Rb Rm Up H1.
 apply (strip_scan.fell_stops P h (P-f) x ws n T v g b (sixGap q) (Trn q r0::Trn n g::older P b) ltac:(lia) Fell Run);fold q.
 - intro r. apply (follows_marks P false r 2 [_]);[discriminate|constructor;[exact (trail_broad.six_bound q (Pnx P) ltac:(unfold Pnx;clear - Q1;lia))|constructor]|discriminate|intro c;exact (margin_range.six_res q)|].
   apply (follows_train P);[exact (conj (proj1 Q3) (proj2 Q1))|exact R0|]. rewrite R2.
   apply (follows_train P);[exact Q4|exact Fee|exact (follows_older P true (rN g) b P1 Old)].
 - destruct b;cbn;lia.
 - clear - Qe. destruct b;cbn;lia.
 - intro R. change (tapeOf (Trn q r0::Trn n g::older P b) R) with (tapeA q (Some r0) (tapeA n (Some g) (tapeOf (older P b) R))). rewrite older_tape.
   unfold r0. rewrite <-(whole_fall q T). apply row_ascent.toll_turn;[exact (proj1 Q3)|]. rewrite (whole_fall q T). exact Whole.
Qed.
Local Opaque rowPrice capital.
End strip_slot.
