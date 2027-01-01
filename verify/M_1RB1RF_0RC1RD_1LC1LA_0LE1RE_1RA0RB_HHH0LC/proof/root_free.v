(* What the rows can do up to a date, as one statement that a parent hands to its child, and the requests that a far side must answer. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require child_height frozen_train level_number machine_rules margin_range pair_start rear_forms register_end register_residue register_state
 root_date_index root_turn row_ascent row_turns size_level suffix_cross token_formula token_window visit_leave visit_loose_row trail_end.
From L3 Require Import pair_start child_enter frozen_word margin_law merge_token row_table row_visit token_balance visit_contact.
Import ListNotations.
Import pair_place root_date_index machine_rules row_visit row_ascent visit_leave row_turns register_state register_end child_enter visit_contact
 visit_loose_row pair_start root_turn child_height suffix_cross merge_token margin_law row_table register_residue frozen_word level_number rear_forms
 frozen_train token_window token_formula size_level.
Local Open Scope nat_scope.
(* What the rows can look like at a date: the tape X stands behind the register. *)
Definition visitState := side -> nat -> Q*tape -> Prop.
(* Every visit beyond the rows is one request: a stop of the register, a band
   for the amount that comes back, and a class of words left behind the rows. *)
Record deal := Deal { stop:side->side->Q*tape->Prop; price:nat->Prop; rear:side->Prop }.
(* The machine can answer at the word R, whatever stands to the left. *)
Definition answers D R := forall l c,stop D l R c ->
 exists T v,(price D v /\ rear D T) /\ c -[tm]->* row_visit.ready l ([S0]^^v *> T).
(* The rows can make the request and take the amount. *)
Definition issue P (f:nat->Z) D (B:visitState) R j z :=
 forall next c,exits P (f j) z (stop D) next -> B (tapeZ P z R) j c ->
 exists T v dst,(price D v /\ rear D T) /\ c -[tm]->+ dst /\ B (tapeZ P (next v) T) (S j) dst.
(* The first m visits of the rows: each turns the tape behind the register into the next one. *)
Definition visits P (f:nat->Z) m (B:visitState) := forall j X c Y,
 j<m -> B X j c -> turnsTo P (f j) X Y -> exists dst,c -[tm]->+ dst /\ B Y (S j) dst.
Definition serves P f m (B:visitState) := visits P f m B /\ forall R D,answers D R -> forall j z,j<m -> issue P f D B R j z.
Lemma run_climb {P f m B R} (Walk:visits P f m B) {i q z w c} :
 climbs P f i q z w -> B (tapeZ P z R) i c -> i+q<=m -> exists dst,c -[tm]->* dst /\ B (tapeZ P w R) (i+q) dst.
Proof.
 revert i z c. induction q as [|q IH];intros i z c T Start Bound.
 - destruct T. rewrite Nat.add_0_r. exists c. exact (conj (evstep_refl _ _) Start).
 - destruct T as (t & One & More).
   destruct (Walk i _ c _ ltac:(lia) Start (One R)) as (mid & Move & Next).
   replace (i+S q) with (S i+q) in Bound |- * by lia.
   destruct (IH _ _ _ More Next Bound) as (dst & Rest & Done).
   exists dst. exact (conj (evstep_trans _ _ _ _ (progress_evstep _ _ _ Move) Rest) Done).
Qed.
Local Opaque token_balance.balanceAt.
(* What a contact pays: between 4^(e-2) and 80*4^e. *)
Definition pricedAt e v := (p4 (e-2)<=Z.of_nat (v+2)<=80*p4 e)%Z.
Lemma power_unit e : power e=(64*p4 e)%Z.
Proof. unfold power. rewrite register_size.p4plus. change (p4 3) with 64%Z. lia. Qed.
(* Every contact beyond the rows, for both origins: the register meets the rear of one kind with the gap g, spends at most
   4^(e+3) of it, and leaves the rear of the other kind. *)
Theorem behind_pays o (a:bool) r p q b s B g l c : let e:=(if a then 5 else 3)+(q+(p-2)) in 11<=p -> p+4<=q<=3*(p-2) ->
 margin 5 (p4 (S (p-2))) (if a then K1 else KE) (if a then 1 else 0) q b s -> (Z.of_nat B<=256*p4 q)%Z -> (power e<=Z.of_nat g)%Z ->
 holding s B l (behind o r a p g) c ->
 exists v f,(p4 e<=16*Z.of_nat (v+2)<=128*p4 e+32)%Z /\ (Z.of_nat g-power e<=Z.of_nat f<=Z.of_nat g)%Z /\
  c -[tm]->+ row_visit.ready l ([S0]^^v *> behind o r (negb a) e f).
Proof.
 intros e P Q M Mass Funds Hold. rewrite power_unit in *. pose proof (four_pos e). pose proof (four_pos (p-2)).
 destruct (cross_behind o a 5 (S (p-2)) (p-2) q b s ltac:(lia) ltac:(lia) M) as (n & len & st & b' & Step & Good & Ln & Len).
 pose proof (register_size.compare_p4 (6+(p-2)) q ltac:(lia)) as C. pose proof (register_size.compare_p4 (6+q) e ltac:(unfold e;destruct a;lia)) as D.
 rewrite register_size.p4plus in C,D. change (p4 6) with 4096%Z in C,D. pose proof (register_size.fourS (p-2)).
 destruct (margin_gap 5 (p4 (S (p-2))) (rearKind o (negb a)) (rearHead o (negb a)) e b' st s (leftBy (rearKind o a) (rearHead o a) (p-2)) n len B l g r c ltac:(lia) ltac:(lia) ltac:(unfold e;destruct a;lia)
   ltac:(destruct o,a;cbn;lia) Good Step Ln Hold ltac:(lia) ltac:(lia)) as (v & f & Pay & Gap & Run).
 exists v,f. split;[exact Pay|]. split;[lia|exact Run].
Qed.
(* So both contacts of a level are requests, for as long as the credit of the gap lasts. *)
Definition turns (Kept:bool->nat->side->Prop) E :=
 (forall q p R,let e:=sizeD q (p-2) in scales3 q (p-2) -> e<=E -> Kept true p R ->
   answers (Deal (turnStop q) (pricedAt e) (Kept false e)) R) /\
 (forall C h R,let e:=dbHeight C h in spacing C h -> e<=E -> Kept false h R ->
   answers (Deal (looseStop (PEof C)) (pricedAt e) (Kept true e)) R).
Theorem rear_turns o r i top E : E+3<=i -> turns (kept i top (behind o r)) E.
Proof.
 intro Cap.
 assert (Go:forall (a:bool) p q b s B R l c e,e=(if a then 5 else 3)+(q+(p-2)) -> 11<=p -> p+4<=q<=3*(p-2) -> e<=E ->
   margin 5 (p4 (S (p-2))) (if a then K1 else KE) (if a then 1 else 0) q b s -> (Z.of_nat B<=256*p4 q)%Z ->
   kept i top (behind o r) a p R -> holding s B l R c ->
   exists T v,(pricedAt e v /\ kept i top (behind o r) (negb a) e T) /\ c -[tm]->* row_visit.ready l ([S0]^^v *> T)).
 { intros a p q b s B R l c e Ee P Q Le M Mass (g & Top & Money & Eq) Hold. rewrite <-Eq in Hold.
   destruct (spend i p e g ltac:(destruct a;lia) ltac:(lia) Money) as [Funds Next]. pose proof (four_pos (e+3)) as P0. fold (power e) in P0.
   subst e. set (e:=(if a then 5 else 3)+(q+(p-2))) in *.
   destruct (behind_pays o a r p q b s B g l c P Q M Mass ltac:(fold e;lia) Hold) as (v & f & Pay & Gap & Run). fold e in Pay,Gap,Run.
   pose proof (p4plus 2 (e-2)) as E2.
   replace (2+(e-2)) with e in E2 by (clear - Q P;unfold e;destruct a;lia). change (p4 2) with 16%Z in E2. pose proof (four_pos (e-2)).
   exists (behind o r (negb a) e f),v. split;[|exact (progress_evstep _ _ _ Run)]. split;[unfold pricedAt;lia|]. exists f. split;[lia|]. exact (conj (Next f (proj1 Gap)) eq_refl). }
 split.
 - intros q p R e (P & Q & Q3) Le Held l c (I & B & Mid & Mass & Hold). pose proof (four_pos q).
   exact (Go true p q _ _ B R l c e ltac:(unfold e,sizeD,z3;lia) ltac:(lia) ltac:(lia) Le (middle_margin q (p-2) I Q Mid) ltac:(lia) Held Hold).
 - intros C h R e Size Le Held l c (D & B & (Band & Mass) & Hold). unfold spacing in Size.
   exact (Go false h (PEof C) _ _ B R l c e ltac:(unfold e,dbHeight,endHeight;lia) ltac:(lia) ltac:(lia) Le (loose_margin (PEof C) (S (h-2)) D ltac:(lia) ltac:(lia) Band) Mass Held Hold).
Qed.
(* A level begins with the root at its date 0. In front of it stands a loose row, like the one that any row receives
   from its parent; e is the height of the register that the first contact leaves. *)
Definition registerAt o n e i top r c := let P:=pair_place.upperP (level_number.level n) in
 exists h u R,(spacing P h /\ dbHeight P h=e) /\ visit_loose_row.short_gap P u /\ kept i top (behind o r) false h R /\
 root_date_index.freeAtO o (S n) (tapeZ P (row_turns.singleton P u) R) 0 c.
Local Transparent token_balance.balanceAt.
Local Opaque margin_range.BQ.
(* A register of size q behind a suffix of width p. *)
Theorem direct_leaf s p q I B l c :
 separation q p -> middle q I -> (Z.of_nat B<=8*p4 q)%Z ->
 holding (firstOdd q I) B l (suffix s p) c -> crosses (p+q+1) l c.
Proof.
 intros (A1 & A2 & A3) M L Start. pose proof (four_pos q).
 exact (cross_blank 5 s p q K1 1 _ _ B l c ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) eq_refl (le_n 1) (middle_margin q p I A2 M) ltac:(lia) Start).
Qed.
Local Transparent margin_range.BQ.
Local Open Scope nat_scope.
Local Open Scope nat_scope.
Local Opaque upperP freeAtO.
Local Transparent upperP freeAtO.
Local Opaque level.
(* If the gap behind the rear of a turn is too small to end in, the register takes it in and stands in front of the word r. *)
Theorem behind_opens o q p I B g r Y l c : let e:=visit_contact.sizeD q (p-2) in let k:=rearKind o false in let h:=rearHead o false in
 scales3 q (p-2) -> pair_start.middle q I -> (Z.of_nat B<=8*p4 q)%Z -> (power p<=Z.of_nat g<=p4 (e-3))%Z ->
 (32*margin_rate.keep k Y<=Z.of_nat (1+h)*p4 e)%Z -> holding (pair_start.firstOdd q I) B l (behind o r true p g) c ->
 exists Hd V B' d,c -[tm]->* d /\ holding (k,Hd,e,V) B' l r d /\ margin 8 Y k h e (bres V) (k,Hd,e,V) /\ (Z.of_nat B'<=8*p4 q+p4 e)%Z.
Proof.
 intros e k h (P & Q & Q3) Mid Cap (Low & High) Kp Hold. rewrite power_unit in Low.
 pose proof (p4plus 3 (e-3)) as E3. replace (3+(e-3)) with e in E3 by (unfold e,visit_contact.sizeD,z3;lia). change (p4 3) with 64%Z in E3.
 pose proof (p4plus 2 (p-2)) as E2. replace (2+(p-2)) with p in E2 by lia. change (p4 2) with 16%Z in E2. set (top:=p4 (e-3)) in *. clearbody top. unfold behind in Hold. assert (E:e=5+(q+(p-2))) by (unfold e,visit_contact.sizeD,z3;lia). clearbody e. subst e. set (w:=p-2) in *. pose proof (four_pos w).
 destruct (cross_behind o true 5 (S w) w q _ _ ltac:(lia) ltac:(lia) (middle_margin q w I Q Mid)) as (n & len & st & b & Step & Good & Ln & Len). rewrite fourS in Len.
 destruct (open_gap (p4 (S w)) Y k h _ _ _ (leftBy (rearKind o true) (rearHead o true) w) n len st B l g r c ltac:(rewrite fourS;lia)
   Good Step ltac:(lia) ltac:(rewrite E3;lia) Kp Hold) as (Hd & V & d & Run & Next & M).
 exists Hd,V. do 2 eexists. split;[exact Run|]. split;[exact Next|]. split;[exact M|lia].
Qed.
(* The register crosses the train before the far word and then that word. *)
Theorem cross_leaf j v q p b I B l src :
 let e:=visit_contact.sizeD q (p-2) in
 far_scale e v -> (power p<=Z.of_nat b<=p4 (e-3))%Z -> scales3 q (p-2) ->
 pair_start.middle q I -> (Z.of_nat B<=8*p4 q)%Z ->
 holding (pair_start.firstOdd q I) B l (behind false (right_at j v) true p b) src ->
 crosses (v+e) l src.
Proof.
 intros e Size Gap Scale Mid Cap Hold. pose proof Size as (S1 & S2 & S3). pose proof (four_pos v).
 pose proof (compare_p4 (7+v) e ltac:(lia)) as Ev. pose proof (compare_p4 (3+q) (v+e) ltac:(unfold e,visit_contact.sizeD,z3;lia)) as C1. pose proof (compare_p4 (3+e) (v+e) ltac:(lia)) as C3.
 rewrite p4plus in Ev,C1,C3. change (p4 7) with 16384%Z in Ev. change (p4 3) with 64%Z in C1,C3.
 destruct (behind_opens false q p I B b _ (p4 (S v)) l src Scale Mid Cap Gap ltac:(rewrite fourS;unfold margin_rate.keep;cbn [isV rearKind rearHead];fold e;lia) Hold) as (Hd & V & B' & mid & Walk & Next & M & Mass). fold e in Mass. pose proof (four_pos q). pose proof (four_pos e).
 destruct (far_leaf j v e _ _ B' l mid Size (bres_lt _) M ltac:(lia) Next) as (s & w & x & A & Pd & Run).
 exists s,w,x. exact (conj A (conj Pd (evstep_progress_trans _ _ _ _ Walk Run))).
Qed.
Local Transparent level.
Local Transparent upperP.
Lemma cap_small ka : (capK ka=8*p4 (PK ka)+27)%Z.
Proof. unfold capK. reflexivity. Qed.
Local Opaque upperP.
