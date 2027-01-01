(* The rows of a level run through their turns down to the root, by one induction over the table. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require contact_height level_number machine_rules price_charge_at price_register register_state root_date_index root_free root_last_turn
 root_row root_turn row_after_cut row_order row_prefix row_read_back row_tenth row_toll row_turns size_costs slot_above slot_edge slot_law
 slot_two_read slot_two_words strip_head strip_row suffix_cross train_step visit_landing visit_leave visit_loose_row word_older row_merge.
From L3 Require Import row_gaps cut_date cut_table row_ledger row_table row_visit slot_clear stop_opening token_balance visit_contact visit_step.
Import ListNotations.

Module stack_rows.
Import row_table row_turns row_after_cut register_state cut_table machine_rules row_tenth.
Local Open Scope nat_scope.
(* A row that starts in range and makes ordinary visits before the date u. Only the price of the last one may be above the ceiling (cut_table). *)
Record standing d r u : Prop := {
 s_plain : root_last_turn.plainRow d r; s_odd : (r mod 2=1)%Z; s_date : 13<=u;
 s_held : forall v,v<u -> within d r v=true }.
Section Standing.
Variables (d:ldat) (r:Z) (u:nat).
Hypothesis H : standing d r u.
Local Notation P := (dP d).
Local Notation h := (thirdLength u).
Let RA := root_last_turn.plain_size _ _ (s_plain _ _ _ H).
Let Pl := s_plain _ _ _ H.
Let U13 := s_date _ _ _ H.
Lemma tail : localDate (S h)<=u<=localDate (S h)+3.
Proof. exact (third_tail u (Nat.le_trans 9 13 u ltac:(lia) U13)). Qed.
Let Tail := tail.
Lemma held_prefix v : S v<u -> row_prefix.rowPrefix d r v.
Proof. intro L. exact (conj Pl (conj (s_odd _ _ _ H) (cut_table.paid_before d r (proj1 Pl) u v (s_held _ _ _ H) L))). Qed.
Lemma visit a : a<u -> row_prefix.ordinary d r a.
Proof.
 intro A. destruct (cut_table.within_price d r (proj1 Pl) a (s_held _ _ _ H a A)) as (Cap & Call). exact (conj Pl (conj (conj (s_odd _ _ _ H) Cap) Call)).
Qed.
(* The last call: its price need not be paid. *)
Lemma blocks : slot_edge.fourCalls d r (localDate h).
Proof.
 split;[apply held_prefix;unfold localDate in *;lia|]. apply (proj2 (proj2 (visit (localDate h+3) ltac:(unfold localDate in *;lia)))).
 unfold localDate. replace (5+4*h+3) with (0+(4+2*h)*2) by lia. exact (Nat.Div0.mod_add 0 _ 2).
Qed.
Lemma slot_held : slot_law.slotOK P (returnFields d r u).
Proof.
 pose proof Tail as (S0 & S3). replace u with (localDate (S h)+(u-localDate (S h))) by lia. rewrite (word_older.fields_at d r h (u-localDate (S h))) by lia. unfold word_older.phase,row_turns.rowGap.
 replace (localDate (S h)) with (localDate h+4) by (unfold localDate;lia).
 apply slot_law.slot_any;[exact (proj1 blocks)|exact (proj2 blocks)| |intros a A;apply (proj2 (proj1 (proj2 (visit a ltac:(unfold localDate in *;lia)))))];unfold localDate in *;lia.
Qed.
(* The child has made its last call. The row walks on to the date u, and there the tape has its saved markers in front, then its slot,
   and then what the child left. *)
Lemma arrive m A X c : u<=m -> root_free.serves P (rowIn d r) m A -> slot_edge.overV A d r X h c ->
 exists dst,c -[tm]->* dst /\ A (trailR (row_order.passGaps d r u (u/2)) (visit_bill.slotTape P (returnFields d r u) X)) u dst.
Proof.
 intros L (Walk & _) Start.
 destruct (slot_edge.row_run d r (localDate (S h)) (u-localDate (S h)) (rowGap d r h,None,None) []) as (Run & _).
 { intros i I. apply visit. lia. }
 { exact (visit_step.bare_roomy _ _ RA (slot_edge.call_rich _ _ _ blocks)). }
 { unfold onDate,localDate. cbn [visit_slot.phaseR]. symmetry. apply (Nat.mod_unique _ _ (4+2*h));lia. }
 { cbn [visit_slot.phaseR]. lia. }
 destruct (root_free.run_climb (R:=X) Walk Run Start ltac:(lia)) as (dst & Move & Next).
 replace (localDate (S h)+(u-localDate (S h))) with u in Next by lia.
 exists dst. split;[exact Move|]. rewrite <-(row_after_cut.clock_keep d r u _ [] X). exact Next.
Qed.
End Standing.
(* An unpaid row: at the date u, before its deadline, its price y is above its
   ceiling and below its toll, and too high for an ordinary visit. It makes one more turn and leaves a new slot.
   Let X=4^P and A the charge of y. The turn depends on y and u alone:
     y>=8.67 X, or y>AP, u odd    the head drops below the last marker
     y<8.67 X, u even, 15 A>352 X the word falls down a strip, or below them all
   Both end in `installs`: the turn, and the state of the row after it. *)
Local Notation AP := price_register.AP.
Record freeRow d r (u f:nat) : Prop := {
 k_row : standing d r u; k_adic : slot_clear.settled d r f u;
 k_past : within d r u=false; k_low : (rowPrice d r u<price_register.tollL (dP d))%Z;
 k_fee : slot_two_read.sameDigits (dP d) f (rowPrice d r (u-2)) (rowPrice d r (u-1)) }.
(* A paid row keeps its slot. An unpaid row installs a new one in exactly one turn, and is then in the state of a paid row. *)
Definition installs d r u := exists l,row_read_back.rowList d r u (S u) (u/2) l /\ row_after_cut.canKeep d r (S u) (u/2) /\
 forall T,row_ascent.turnsTo (dP d) (rowIn d r u) (trailR (row_order.passGaps d r u (u/2)) (visit_bill.slotTape (dP d) (returnFields d r u) T)) (row_read_back.rowTape d r (S u) (u/2) l T).
Section Row.
Variables (d:ldat) (r:Z) (u fb:nat).
Hypothesis H : freeRow d r u fb.
Local Notation P := (dP d).
Local Notation y := (rowPrice d r u).
Local Notation h := (thirdLength u).
Let St := k_row _ _ _ _ H.
Let RA := root_last_turn.plain_size _ _ (s_plain _ _ _ St).
Let Pl := s_plain _ _ _ St.
Let U13 := s_date _ _ _ St.
Let Tl := k_low _ _ _ _ H.
Let V := proj1 Pl.
Let D4 := proj1 (proj2 Pl).
Let Big : N.to_nat 976<=P := proj1 (proj1 RA).
Let Y0 := row_order.price_nonneg d r u V.
(* The date before is paid: after an unpaid one the price would be at the toll. *)
Lemma prior v : 1<=v<u -> earlyPrice P (rowPrice d r v).
Proof.
 intro L. assert (Top:(rowPrice d r (u-1)<=dM d)%Z).
 { apply Z.nlt_ge. intro C. pose proof (after_unpaid d r V (u-1) C) as T. replace (S (u-1)) with u in T by lia. lia. }
 exact (row_after_cut.paid_early d r (u-1) v (conj Pl (conj (s_odd _ _ _ St) Top)) ltac:(lia)).
Qed.
Lemma last_digit : (y mod 4=3)%Z.
Proof. exact (root_last_turn.plain_digit d r u (u/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia)). Qed.
Lemma odd_price : (y mod 2=1)%Z.
Proof. pose proof last_digit. lia. Qed.
Lemma unpaid_marker : row_order.wideMarker d r u=u/2.
Proof. exact (strip_scan.mark_half d r u V Tl). Qed.
Lemma Ad : slot_clear_numbers.adicAt P fb y.
Proof. pose proof (k_adic _ _ _ _ H u (le_n u)) as Ad. rewrite unpaid_marker in Ad. exact Ad. Qed.
Lemma slot_phase : visit_slot.phaseR (returnFields d r u)=u-localDate (S h) /\ u-localDate (S h)<=3.
Proof. split;[exact (word_older.phase_at d r u ltac:(lia))|]. pose proof (third_tail u ltac:(lia)). lia. Qed.
(* A new slot consumes its first turn. The register walks over the saved markers and takes its turn at the slot, where only the
   last price y counts. From the next date on the slot obeys the same law as that of a paid row. *)
Import slot_two_words.
Theorem given : strip_scan.stops P y (returnFields d r u) -> installs d r u.
Proof.
 intros (m & l & Turn & After). exists (Mark m::l).
 pose proof (strip_row.mass_gain.half_le u) as Hu. pose proof (root_last_turn.emitted_tags d r u Pl) as Fit. rewrite unpaid_marker in Fit.
 rewrite <-Nat.add_1_r in Fit|-* at 1.
 split;[exact (row_read_back.slot_row d r u 1 m l ltac:(lia) ltac:(lia) Fit After)|split].
 - split;[exact (Nat.Div0.div_le_mono _ _ 2 (Nat.le_succ_diag_r u))|exact (row_after_cut.next_toll d r u (u/2) V Hu (proj1 (past _ _ V _ (k_past _ _ _ _ H))))].
 - intro T. pose proof (row_toll.before_toll d r u (u/2) V Hu Tl) as Now. unfold rowIn. rewrite <-row_ledger.marker_zero.
   exact (row_ascent.passes_turn (row_merge.row_passes P _ _ _ ltac:(lia) (u/2) 0 (row_prefix.walked_at d r u (u/2) Pl Hu Now)) (Turn T)).
Qed.
(* ---- the old slot *)
(* The slot holds a fee at the even dates only. *)
Lemma fee_even G a b : returnFields d r u=(G,a,b) -> a<>None -> u mod 2=0.
Proof.
 intros E N. pose proof slot_phase as (S & _). rewrite E in S. pose proof (Nat.div_mod_eq u 2). pose proof (Nat.mod_upper_bound u 2 ltac:(lia)).
 destruct a as [g|];[|congruence]. unfold localDate in S. destruct b;cbn [visit_slot.phaseR] in S;lia.
Qed.
(* At an even date the slot ends in a fee, and the two prices before y
   made the older word if there is one. *)
Lemma slot_fee : u mod 2=0 -> exists g b,
 returnFields d r u=(visit_step.sixGap P,Some g,b) /\ slot_two_read.slotFee P (rowPrice d r (u-2)) (rowPrice d r (u-1)) g b.
Proof.
 intro Ew. pose proof (train_step.big_price P ltac:(lia)) as X6. pose proof slot_phase as (_ & S3). pose proof (slot_held d r u St) as Bg. pose proof (Nat.div_mod_eq u 2). pose proof (third_tail u ltac:(lia)).
 assert (S2:u=localDate (S h)+1 \/ u=localDate (S h)+3) by (unfold localDate in *;lia).
 assert (Fs:returnFields d r u=word_older.phase d r h (u-localDate (S h))) by (rewrite <-word_older.fields_at by lia;f_equal;lia).
 rewrite Fs in Bg|-*. destruct S2 as [E|E].
 - replace (u-localDate (S h)) with 1 in * by lia. destruct Bg as (_ & (L & Up) & _).
   do 2 eexists. split;[reflexivity|].
   split;[exact Up|cbn [slot_law.unitFloor] in L;nia].
 - replace (u-localDate (S h)) with 3 in * by lia. destruct Bg as (_ & (L & Up) & _).
   replace (u-2) with (S (localDate (S h))) by lia. replace (u-1) with (S (S (localDate (S h)))) by lia.
   do 2 eexists. split;[reflexivity|]. split;[exact Up|]. split;[reflexivity|]. split;apply prior;unfold localDate in *;lia.
Qed.
(* At an odd date it is a bare gap, and there the price is above AP. *)
Lemma shape : slot_above.slotShape P fb y (rowPrice d r (u-2)) (rowPrice d r (u-1)) (returnFields d r u).
Proof.
 pose proof (slot_held d r u St) as Bg. destruct (returnFields d r u) as [[G a] b] eqn:F. destruct (paid_end P G a b ltac:(lia) Bg) as (_ & Gap & Old).
 split;[exact Gap|]. split;[exact Old|]. destruct a as [g|].
 - destruct (slot_fee (fee_even _ _ _ F ltac:(discriminate))) as (g' & b' & E & Fee). rewrite F in E. injection E as -> -> ->.
   exact (conj eq_refl (conj Fee (fun _=>k_fee _ _ _ _ H))).
 - intros _. assert (Over:(AP P<y)%Z); [|exact (conj Over (slot_above.gap_fits P y G b (proj1 RA) Over Bg))].
   destruct (past _ _ V _ (k_past _ _ _ _ H)) as (_ & Over). destruct (Nat.eqb_spec (u mod 2) 0) as [Ew|_];[|exact Over].
   destruct (slot_fee Ew) as (g & b' & E & _). rewrite F in E. discriminate E.
Qed.
(* One turn of an unpaid row. This holds at the root as well as on the
   rows above it: nothing uses the position of the row in a stack. *)
Theorem unpaid_turn : installs d r u.
Proof.
 apply given. apply (slot_above.unpaid_slot P fb y (rowPrice d r (u-2)) (rowPrice d r (u-1)) _ RA Ad odd_price Tl);[|exact shape].
 pose proof (row_tenth.ap_form _ (proj1 RA)) as Af. destruct (past _ _ V _ (k_past _ _ _ _ H)) as (_ & Over).
 unfold price_charge_at.callable,price_charge_at.chargeAt in *. destruct (u mod 2=?0);lia.
Qed.
End Row.
(* The date bound settles the two prices before the date too. *)
Theorem free_at k i r u : let d:=mkLd k i in i+4<=k -> cut_date.dateOK k i u ->
 slot_two_read.sameDigits (dP d) (slot_clear.floorR k (S i)) (rowPrice d r (u-2)) (rowPrice d r (u-1)).
Proof.
 intros d I Day. exists (-15*row_table.cT k i)%Z.
 split;apply (slot_clear.value_digits k i I r _ _);[pose proof (Nat.Div0.mul_div_le (u-2) 2)|pose proof (Nat.Div0.mul_div_le (u-1) 2)];
  [pose proof (cut_date.elapsed k i u (u-2-(u-2)/2) I Day ltac:(lia))|pose proof (cut_date.elapsed k i u (u-1-(u-1)/2) I Day ltac:(lia))];lia.
Qed.
(* The table of a level, and the turn that a row takes at its stop. *)
(* What the entry i of the table gives at its date u, with the deadline
   m and the value r. The last entry below the contact row stops at 49, 50 or 51, so it makes ten calls. *)
Local Notation tier := row_table.mkLd.
Record facts k i r u m : Prop := {
 row_stands : standing (tier k i) r u; row_date : cut_date.dateOK k i u; row_due : u<=m;
 row_past : u<m -> within (tier k i) r u=false;
 row_top : i+4=k -> u<52 }.

(* The table of a level. C is the first unpaid date of the root and q its deadline. *)
Theorem table o k q i : row_turns.rootDateO o k<=q -> i+4<=k ->
 facts k i (stackValue o k i) (stopAt o k q i) (dueAt o k q i).
Proof.
 intros L I. assert (K:4<=k) by lia. destruct (cut_table.calendar o k q K L) as (Day & Dates).
 destruct (stop_spec o k q i) as (B & Stop & Paid).
 pose proof (Day i ltac:(lia)) as Date.
 set (u:=stopAt o k q i) in *. pose proof (cut_date.date_low _ _ _ Date ltac:(lia)) as Start.
 destruct (row_tenth.inward o k i ltac:(lia)) as (Pl & Odd & _).
 refine (Build_facts _ _ _ _ _ (Build_standing _ _ u Pl Odd ltac:(lia) Paid) Date B Stop _).
 intro E. pose proof (Dates i I) as H. replace (k-4-i) with 0 in H by lia. change (4^0) with 1 in H. fold u in H. lia.
Qed.

(* A row that can make one turn goes on to its deadline m. *)
Lemma goes_on d r u f m A R : root_last_turn.plainRow d r -> slot_clear.settled d r f u -> 9<=u -> N.to_nat 512<=dP d ->
 root_free.serves (dP d) (rowIn d r) m A -> forall n v z l c,v+n=m -> u<=v ->
 row_read_back.rowList d r u v z l -> row_after_cut.canKeep d r v z -> A (row_read_back.rowTape d r v z l R) v c ->
 exists z' l' dst,c -[tm]->* dst /\ row_read_back.rowList d r u m z' l' /\ row_after_cut.canKeep d r m z' /\ A (row_read_back.rowTape d r m z' l' R) m dst.
Proof.
 intros Pl Cl U Big (Walk & _). induction n as [|n IH];intros v z l c E V Row K Start.
 - replace m with v by lia. exists z,l,c. split;[constructor|]. exact (conj Row (conj K Start)).
 - destruct (row_read_back.next_turn d r u f Pl Cl U Big v z l V Row K) as (Row1 & K1 & Turn).
   destruct (Walk v _ _ _ ltac:(lia) Start (Turn R)) as (s & Path & Next).
   destruct (IH (S v) _ _ s ltac:(lia) ltac:(lia) Row1 K1 Next) as (z' & l' & dst & Go & End).
   exists z',l',dst. exact (conj (evstep_trans _ _ _ _ (progress_evstep _ _ _ Path) Go) End).
Qed.
End stack_rows.

Module stack_tower.
Import row_table row_turns cut_table stack_rows row_visit root_free slot_two_words machine_rules.
Local Open Scope nat_scope.
Local Opaque rowPrice price_register.tollL row_turns.feeAt.
Section Row.
Variables (k i:nat) (r:Z) (u m:nat).
Hypothesis I : i+4<=k.
Let K : 4<=k := Nat.le_trans _ _ _ (Nat.le_add_l 4 i) I.
Local Notation d := (row_table.mkLd k i).
Hypothesis Facts : facts k i r u m.
Local Notation h := (thirdLength u).
Local Notation y := (rowPrice d r u).
Local Notation P := (dP d).
Let Date := row_date _ _ _ _ _ Facts.
Let St := row_stands _ _ _ _ _ Facts.
Let Reg := root_last_turn.plain_size _ _ (s_plain _ _ _ St).
Let Pl := s_plain _ _ _ St.
Let F49 := cut_date.date_low _ _ _ Date I.
Lemma settled_at v : u<=v -> slot_clear.settled d r (slot_clear.floorR k (S i)) v.
Proof. exact (slot_clear.clear_after k i r u v I Date). Qed.
Lemma free : u<m -> (y<price_register.tollL P)%Z -> stack_rows.freeRow d r u (slot_clear.floorR k (S i)).
Proof.
 intros L Low.
 exact (stack_rows.Build_freeRow d r u _ St (settled_at _ (le_n _)) (row_past _ _ _ _ _ Facts L) Low (stack_rows.free_at k i r u I Date)).
Qed.
(* From the cut to the deadline, for the root and for every row. A row that pays its toll keeps its slot. A price below the toll leaves
   time for one more turn. A row that stops at its deadline takes no turn, so nothing is asked of its price. *)
Theorem to_deadline A R c : serves P (rowIn d r) m A ->
 A (trailR (row_order.passGaps d r u (u/2)) (visit_bill.slotTape P (row_after_cut.returnFields d r u) R)) u c ->
 exists z l dst,c -[tm]->* dst /\ row_read_back.rowList d r u m z l /\
  (u<m \/ (price_register.tollL P<=y)%Z -> row_after_cut.canKeep d r m z) /\ A (row_read_back.rowTape d r m z l R) m dst.
Proof.
 intros Serve Start. pose proof (row_due _ _ _ _ _ Facts) as L. pose proof (proj1 (proj1 Reg)) as Size.
 pose proof (stack_rows.goes_on d r u _ m A R Pl (settled_at _ (le_n _)) ltac:(lia) ltac:(lia) Serve) as On.
 pose proof (row_tenth.ap_form _ (proj1 Reg)). pose proof (size_costs.A_big _ (proj1 Reg)).
 pose proof (proj2 (proj1 (proj2 (stack_rows.visit d r u St (u-1) ltac:(lia))))) as B.
 pose proof (row_read_back.returned_law d r u Pl ltac:(lia) ltac:(lia) (stack_rows.slot_held d r u St) ltac:(lia)) as Held.
 rewrite <-row_read_back.returned_tape in Start.
 destruct (Z_lt_ge_dec y (price_register.tollL P)) as [Low|Pays].
 - destruct (Nat.eq_dec u m) as [E|N].
   + rewrite <-E. do 3 eexists. split;[constructor|]. split;[exact Held|]. split;[lia|exact Start].
   + destruct (stack_rows.unpaid_turn d r u _ (free ltac:(lia) Low)) as (l & Row & Can & Turn). rewrite row_read_back.returned_tape in Start.
     destruct (proj1 Serve u _ _ _ ltac:(lia) Start (Turn R)) as (s & Path & Next).
     destruct (On (m-S u) (S u) _ l s ltac:(lia) ltac:(lia) Row Can Next) as (z & l' & dst & Go & Row' & Can' & End).
     exists z,l',dst. exact (conj (evstep_trans _ _ _ _ (progress_evstep _ _ _ Path) Go) (conj Row' (conj (fun _=>Can') End))).
 - destruct (On (m-u) u _ _ c ltac:(lia) (le_n _) Held (conj (le_n _) (Z.ge_le _ _ Pays)) Start) as (z & l & dst & Go & Row & Can & End).
   exists z,l,dst. exact (conj Go (conj Row (conj (fun _=>Can) End))).
Qed.
End Row.
Local Transparent rowPrice price_register.tollL row_turns.feeAt.
(* One induction over the rows of a level, for either origin. A row begins at date 0, opens the next row at its visit
   eight, and when that row has made all its visits it goes on to its own deadline. *)
Import row_order.
Local Notation tier := row_table.mkLd.
(* The table of a level: the root is the entry 0, the M rows above it
   follow, and the entry N = M+1 is the contact row. *)
Section Tower.
Import cut_table.
Variables (o:bool) (n q:nat).
Local Notation k := (level_number.level n).
Local Notation N := (S n).
Local Notation rs := (row_tenth.stackValue o k).
Local Notation cut := (stopAt o k q).
Local Notation due := (dueAt o k q).
Local Notation R := (dP (tier k N)).
Local Notation toll i := (token_balance.tollL (dP (tier k i))).
Hypothesis Late : row_turns.rootDateO o k<=q.
Lemma inside i : i<N -> i+4<=k. Proof. clear Late. unfold level_number.level. lia. Qed.
Lemma entry i : i<N -> facts k i (rs i) (cut i) (due i).
Proof. intro I. exact (table o k q i Late (inside i I)). Qed.

(* The last call of a row sends the last amount of the next row. All prices before that call are paid, so the gap that the call before it left bounds this amount, and with it the last fee. *)
Lemma last_fee i : S i<N -> row_after_cut.feeBound (tier k (S i)) (rs (S i)) (due (S i)-1).
Proof.
 intro I. assert (I0:i<N) by lia. pose proof (row_stands _ _ _ _ _ (entry i I0)) as St. pose proof (s_date _ _ _ St) as F0.
 pose proof (s_plain _ _ _ St) as Pl. pose proof (blocks _ _ _ St) as Pay.
 pose proof (tail _ _ _ St) as Q. change (thirdLength (cut i)) with (due (S i)) in *. destruct (due (S i)) as [|j]; [unfold localDate in Q;lia|].
 replace (S j-1) with j by lia. set (d:=tier k i) in *. set (r:=rs i) in *.
 destruct (slot_edge.earlier_call d r (localDate (S j)) (localDate j) Pay ltac:(unfold localDate;lia)) as (Three & Fourth).
 destruct (slot_law.row_gap d r (localDate j) Three Fourth) as ((_ & G) & _).
 fold (rowGap d r j) in G. pose proof (contact_height.sent_below d r j Pay) as B. rewrite (slot_edge.stream_law d r j (proj1 Pay)) in B.
 pose proof (register_size.compare_p4 (dP d) (Pnx (dP d)) ltac:(unfold Pnx;lia)) as Up.
 pose proof (proj2 (pair_amount.costs_positive _ (proj1 (size_row.size_row.regA_PL k (S (S i)) ltac:(unfold level_number.level;lia))))) as Toll.
 unfold row_after_cut.feeBound,row_order.valueAt. rewrite row_ledger.marker_zero.

 change (row_ledger.inputAt (dlam (tier k (S i))) (dkap (tier k (S i))) (rs (S i)) j) with (row_turns.childClock d r j).
 change (dP (tier k (S i))) with (Pnx (dP d)). change (size_costs.PL k (S (S i))) with (Pnx (dP d)) in Toll. pose proof (register_size.four_pos (Pnx (dP d))). clear - B G Up Toll H. lia.
Qed.

(* The rows from the entry i on leave one list l. They have paid for it at P+4 cells a date, down to the ten
   visits of the contact row, and it can be read from the width of that row on. *)
Definition behindRow i l := let P:=dP (tier k i) in
 cellsOf l+wordsOf l+10*(R+4)<=due i*(P+4) /\ good 0 (R+R/8+1) l.
Lemma smaller_size a : forall i,i+a=N -> dP (tier k i)<=R.
Proof.
 clear Late. induction a as [|a IH];intros i E;[replace i with N by lia;exact (le_n _)|].
 specialize (IH (S i) ltac:(lia)). change (dP (tier k (S i))) with (Pnx (dP (tier k i))) in IH. unfold Pnx in IH. lia.
Qed.
(* A row at any date j from its cut on and the rows behind it leave one list that can be read.
   A child's visit costs Pnx P + 4, exactly four passes of width P + 3. Of j passes, at most one more than j-u
   go to the return and four for each child visit. The reader has the rest, so the row pays for the list. *)
Lemma left_list i z l b j w : let d:=tier k i in let r:=rs i in let u:=cut i in let P:=dP d in
 i<N -> row_read_back.rowList d r u j z l -> u<=j -> row_after_cut.feeBound d r (j-1) -> behindRow (S i) b ->
 Pnx P+P/8+1<=w -> R+R/8+1<=w+((j-u)*(P+3)+u/2) -> let L:=(marksOf (row_order.passGaps d r j z)++l)++b in
 good 0 w L /\ (j-u)*(P+3)+u/2+row_read_back.slotBase d u<=cellsOf L /\ cellsOf L+wordsOf L+10*(R+4)<=j*(P+4).
Proof.
 intros d r u P I Row At Fee (Price & Good) W1 W2 L. pose proof (entry i I) as Fa.
 pose proof (row_stands _ _ _ _ _ Fa) as St. pose proof (s_date _ _ _ St) as F49.
 pose proof (proj1 (proj1 (root_last_turn.plain_size _ _ (s_plain _ _ _ St)))) as Size.
 change (dP (tier k (S i))) with (Pnx P) in Price,Good. change (due (S i)) with (thirdLength u) in Price. change (dP (tier k i)) with P in Size. fold u in F49.
 pose proof Row as (_ & Sl & Sh & _). change (dP d) with P in Sl,Sh.
 destruct (row_read_back.whole_list d r u j z l w Row Fee ltac:(change (dP d) with P;lia) W1) as (G & C & Wd).
 pose proof (tail _ _ _ St) as Tail. fold u in Tail. unfold localDate in Tail. pose proof (Nat.Div0.mul_div_le u 2) as H2.
 pose proof (Nat.mul_le_mono_r (j-u+4*thirdLength u+7) j (P+3) ltac:(clear - Tail At;lia)) as Passes. unfold Pnx in Price.
 unfold L. rewrite cellsOf_app,wordsOf_app,Wd. split;[|clear - C Passes Price Sl Sh At H2 Tail;lia].
 apply (leads_app _ _ _ slot_two_words.enters);[exact G|].
 refine (leads_more 0 0 _ _ _ _ _ (le_n _) _ Good). clear - C W2 Sl;lia.
Qed.
(* The row i at its deadline: its own list, the list b of the rows behind it, and the tape Z behind them. *)
Definition rests i (A:visitState) b Z c := let d:=tier k i in let r:=rs i in let u:=cut i in
 exists z l,row_read_back.rowList d r u (due i) z l /\ (u<due i \/ (toll i<=rowPrice d r u)%Z -> row_after_cut.canKeep d r (due i) z) /\
  A (row_read_back.rowTape d r (due i) z l (tapeOf b Z)) (due i) c.
(* The child has made all its visits: the row walks on to its cut, and from there to its deadline. *)
Lemma rise i A b Z c : i<N -> serves (dP (tier k i)) (rowIn (tier k i) (rs i)) (due i) A -> slot_edge.overV A (tier k i) (rs i) (tapeOf b Z) (due (S i)) c ->
 exists dst,c -[tm]->* dst /\ rests i A b Z dst.
Proof.
 intros I V O. pose proof (entry i I) as Fa.
 destruct (arrive _ _ _ (row_stands _ _ _ _ _ Fa) (due i) A _ c (row_due _ _ _ _ _ Fa) V O) as (s & Run1 & Start).
 destruct (to_deadline _ _ _ _ _ (inside i I) Fa A _ s V Start) as (z & l & dst & Run2 & End).
 exists dst. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|]. exists z,l. exact End.
Qed.
(* Such a row and the list behind it are one list again. *)
Lemma rest_list i A b Z c : S i<N -> rests (S i) A b Z c -> behindRow (S (S i)) b -> exists L,behindRow (S i) L /\ A (tapeOf L Z) (due (S i)) c.
Proof.
 intros I (z & l & Row & _ & End) Behind.
 pose proof (smaller_size (N-S (S i)) (S (S i)) ltac:(lia)) as Rn. change (dP (tier k (S (S i)))) with (Pnx (dP (tier k (S i)))) in Rn.
 pose proof (Nat.Div0.div_le_mono (dP (tier k (S i))) R 8 ltac:(unfold Pnx in Rn;lia)) as R8.
 destruct (left_list (S i) z l b (due (S i)) (R+R/8+1) I Row (row_due _ _ _ _ _ (entry (S i) I))
   (last_fee i I) Behind ltac:(lia) (Nat.le_add_r _ _)) as (G & _ & C).
 eexists. split;[exact (conj C G)|]. rewrite !tapeOf_app,tapeOf_marks. exact End.
Qed.
(* The contact row has the deadline 10, and no row stands behind it. *)
Lemma top_row : due N=10 /\ behindRow N [].
Proof.
 pose proof (entry n (le_n _)) as Fa. pose proof (row_top _ _ _ _ _ Fa ltac:(unfold level_number.level;lia)) as Final.
 pose proof (cut_date.date_low _ _ _ (row_date _ _ _ _ _ Fa) (inside n (le_n _))) as F49.
 assert (E:due N=10) by (change (thirdLength (cut n)=10);symmetry;apply (Nat.div_unique _ _ _ (cut n-49));lia).
 split;[exact E|]. split;[rewrite E;exact (le_n _)|apply leads_nil;exact (fun _ E=>E)].
Qed.

Import row_order visit_loose_row root_free root_turn word_older root_row visit_leave pair_place row_tenth.
Variable e:nat.
Local Notation C := (Pnx (upperP k)).
Local Notation E := (farE k e n).
Hypothesis Size : e+n+8<=C /\ C+10<=2*e.
Variable s:nat.
Local Notation W := (size_costs.PL k (2+n)).
Hypothesis Wide : 2*W+7<=s /\ s+7<=Pnx W.
Local Notation FirstTail := (fun p=>s<=p<=s+2).
Local Notation P i := (dP (cut_table.tier k i)).
(* What the words behind the rows can do: they answer both contacts up to the
   height E, and there the far side answers the first crossing. *)
Variable Kept:bool->nat->side->Prop.
Hypotheses (Turns:root_free.turns Kept E)
 (Far:forall T,Kept true E T -> answers (Deal (turnStop (S W)) (suffix_cross.about s) (suffix_cross.tailAt FirstTail)) T).
(* What a row finds at its date 0, with l rows above it. In front of the contact row stands a large seed, and behind it the far side
   has made its first crossing. In front of any other row stands a loose row with a short gap, and the words behind the rows can answer the
   register that reads it. *)
Definition opens l i u T := match l with
 | 0=>row_turns.largeEntry (P i) u /\ suffix_cross.tailAt FirstTail T
 | S _=>visit_loose_row.short_gap (P i) u /\ exists h,spacing (P i) h /\ dbHeight (P i) h=farE k e i /\ Kept false h T end.
(* How a row begins. The first contact reads the loose row and leaves a fresh register. One visit more, and the row makes its first call
   (row_tenth.first_call); with the last row before the contact row the far side answers, and otherwise the rear. At its date nine
   the next row is at its date 0. *)
Lemma begins l i u B T c : i+S l=N ->
 serves (P i) (rowIn (cut_table.tier k i) (rs i)) (due i) B -> opens (S l) i u T -> B (tapeZ (P i) (row_turns.singleton (P i) u) T) 0 c ->
 exists T' u' dst,opens l (S i) u' T' /\ c -[tm]->+ dst /\ slot_edge.overV B (cut_table.tier k i) (rs i) (tapeZ (P (S i)) (row_turns.singleton (P (S i)) u') T') 0 dst.
Proof.
 intros I (Flat & Pay) (Gap & h & Space & Height & Held) Start. assert (Lv:k=n+4) by (unfold level_number.level;lia). assert (I0:i<N) by lia.
 pose proof (entry i I0) as Fa. pose proof (row_stands _ _ _ _ _ Fa) as St. pose proof (root_last_turn.plain_size _ _ (s_plain _ _ _ St)) as Reg. pose proof (s_date _ _ _ St) as F49. pose proof (row_due _ _ _ _ _ Fa) as Du.
 pose proof (heights n e Size i ltac:(lia)) as Low0. destruct (farE_balance k e i ltac:(lia)) as (_ & High & _). pose proof (row_floor k i) as Floor.
 change (size_costs.PL k (2+i)) with (Pnx (P i)) in High,Floor.
 pose proof (held_prefix _ _ _ St 8 ltac:(lia)) as Paid.
 pose proof (proj2 (row_prefix.price_cap _ _ _ (row_prefix.shorter _ _ _ 0 Paid ltac:(lia)))) as X1.
 assert (Land:visit_landing.Lands (P i) (rowIn (cut_table.tier k i) (rs i) 0))
  by (destruct (row_prefix.ordinary_paid _ _ _ 0 Paid ltac:(lia)) as (Pl & (Odd & In0) & _);exact (proj2 (proj2 (row_prefix.row_scan _ _ 0 Pl Odd In0)))).
 destruct (Pay T _ (proj2 Turns _ _ T Space ltac:(rewrite Height;exact Low0) Held) 0 _ ltac:(lia) _ c
   (visit_loose_row.loose_exit _ _ _ Reg Land X1 Gap) Start) as (T0 & y & c0 & (Amount & Held0) & Hit & Fresh).
 cbn [price rear] in Amount,Held0. rewrite Height in Amount,Held0. set (g:=farE k e i) in *. unfold root_free.pricedAt in Amount.
 pose proof (register_size.compare_p4 (2*P i+7) (g-2) ltac:(clear - High Floor Size;unfold Pnx in *;lia)) as Low.
 destruct (slot_edge.row_next _ _ 1 _ [] (row_prefix.ordinary_paid _ _ _ 1 Paid ltac:(lia)) (row_turns.wide_roomy (P i) (y+2-2) Reg ltac:(lia)) eq_refl ltac:(discriminate)) as (Up & Full).
 destruct (Flat 1 _ c0 _ ltac:(lia) Fresh (Up T0)) as (c1 & Move & Fee).
 assert (Ans:exists Pays Leaves,answers (Deal (turnStop (S (P (S i)))) Pays Leaves) T0 /\ forall v,Pays v ->
   (64*register_size.p4 (S (P (S i)))<=Z.of_nat (v+2))%Z /\ forall u' T',Leaves T' -> seeds (P (S i)) v u' -> opens l (S i) u' T').
 { destruct l as [|l].
   - assert (i=n) by lia. subst i. do 2 eexists. split;[exact (Far T0 Held0)|]. intros v V. destruct (large_seed W s v Wide V) as (Pays & Large).
     split;[exact Pays|]. intros x T' Tl Seed. exact (conj (Large x Seed) Tl).
   - destruct (row_sizes k e i ltac:(lia)) as (Fit & Space1 & Near & Height1 & Cap). pose proof (heights n e Size (S i) ltac:(lia)) as Low1.
     change (size_costs.PL k (2+i)) with (P (S i)) in *. do 2 eexists. split;[exact (proj1 Turns _ _ T0 Fit (Nat.le_trans _ _ _ Cap Low1) Held0)|].
     set (j:=visit_contact.sizeD _ _) in *. intros v Band. pose proof Space1 as (_ & Top & _). unfold root_free.pricedAt in Band.
     pose proof (register_size.compare_p4 (3+S (P (S i))) (j-2) ltac:(lia)) as L1. pose proof (register_size.compare_p4 _ _ Top) as L2.
     rewrite register_size.p4plus in L1,L2. change (register_size.p4 3) with 64%Z in L1. change (register_size.p4 5) with 1024%Z in L2.
     split;[clear - Band L1;lia|]. intros x T' Left ((U1 & U2) & _). split;[split;[exact U1|clear - U2 Band L2;lia]|]. exists j. exact (conj Space1 (conj Height1 Left)). }
 destruct Ans as (Pays & Leaves & Ans & Good). pose proof (row_prefix.price_cap _ _ 1 (row_prefix.shorter _ _ _ 1 Paid ltac:(lia))) as Y1.
 assert (Small:(2*Z.of_N (row_ascent.hold (P i) (N.of_nat (y+2-2)) (rowPrice (cut_table.tier k i) (rs i) 1))<=register_size.p4 (S (Pnx (P i))))%Z).
 { pose proof (pair_amount.costs_positive _ (proj1 Reg)). pose proof (register_size.compare_p4 (g+4) (S (Pnx (P i))) ltac:(clear - High Floor Size I Lv;unfold Pnx in *;lia)) as Q.
   pose proof (register_size.compare_p4 (P i) g ltac:(clear - High Floor Size;unfold Pnx in *;lia)) as Q0. rewrite register_size.p4plus in Q. change (register_size.p4 4) with 256%Z in Q.
   unfold row_ascent.hold,row_gaps.gz. clear - Y1 H Q Q0 Amount. lia. }
 destruct (row_tenth.first_call _ _ 8 2 _ B _ T0 Pays Leaves c1 Paid (le_n _) eq_refl Full
   Small Flat ltac:(lia) (fun Q D A z=>Pay Q D A 4 z ltac:(lia)) Ans (fun v V=>proj1 (Good v V)) Fee) as (T1 & v & u1 & c2 & Value & Left & Seed & Run & Next).
 exists T1,u1,c2. split;[exact (proj2 (Good v Value) u1 T1 Left Seed)|]. split;[|exact Next].
 exact (progress_trans _ _ _ _ Hit (progress_trans _ _ _ _ Move Run)).
Qed.
(* The life of row i, from its date 0 to its deadline: it begins, the next row lives its own life, and then the row goes on to its cut and
   its deadline. The contact row, the last one, makes only its ten visits. *)
Theorem life l : forall i u B T c,i+S l=N ->
 serves (P i) (rowIn (cut_table.tier k i) (rs i)) (due i) B -> opens (S l) i u T -> B (tapeZ (P i) (row_turns.singleton (P i) u) T) 0 c ->
 exists T' w b dst,suffix_cross.tailAt (lastTail FirstTail (S (Pnx R))) T' /\ holdAt R w /\ behindRow (S i) b /\
  c -[tm]->+ dst /\ rests i B b (tapeZ R w T') dst.
Proof.
 induction l as [|l IH];intros i u B T c I All Found Start;assert (I0:i<N) by lia;pose proof (row_stands _ _ _ _ _ (entry i I0)) as St;
   pose proof (slot_edge.parent_service _ _ (due (S i)) _ (blocks _ _ _ St) (Nat.le_trans _ _ _ (proj1 (tail _ _ _ St)) (row_due _ _ _ _ _ (entry i I0))) _ All) as Child;
   destruct (begins _ i u B T c I All Found Start) as (T1 & u1 & c1 & Found1 & Run & Next);
   enough (Above:exists T' w b mid,suffix_cross.tailAt (lastTail FirstTail (S (Pnx R))) T' /\ holdAt R w /\ behindRow (S i) b /\
     c1 -[tm]->+ mid /\ slot_edge.overV B (cut_table.tier k i) (rs i) (tapeOf b (tapeZ R w T')) (due (S i)) mid)
     by (destruct Above as (T2 & w & b & mid & Suffix & Hold & Behind & Finish & End);destruct (rise i B b _ mid I0 All End) as (dst & Up & Rest);
       exists T2,w,b,dst;exact (conj Suffix (conj Hold (conj Behind (conj (progress_trans _ _ _ _ Run (progress_evstep_trans _ _ _ _ Finish Up)) Rest))))).
 - replace i with n in * by lia. destruct Found1 as (Seed & Tail). destruct top_row as (Ten & Last). rewrite Ten in *. destruct Child as (Flat & Pay).
   destruct (row_tenth.ten_base (cut_table.tier k N) (rs N) _ _ FirstTail T1 _ c1 (inward o k N ltac:(unfold level_number.level;lia)) (Nat.le_trans _ _ _ (Nat.le_add_l 9 _) (age_floor _))
     Seed (fun p=>guard W s p ltac:(pose proof (row_floor k n : C<=W);lia) Wide) Tail (fun j X c0 Y J=>Flat j X c0 Y (Nat.lt_lt_succ_r _ _ J)) (fun Q D A z=>Pay Q D A 2 z ltac:(lia)) Next) as (T2 & m9 & X & w & Suffix & Finish & At9 & Up9 & Hold).
   destruct (Flat 9 _ m9 _ (le_n _) At9 Up9) as (mid & Turn & End).
   exists T2,w,(@nil obj),mid. exact (conj Suffix (conj Hold (conj Last (conj (progress_trans _ _ _ _ Finish Turn) End)))).
 - destruct (IH (S i) u1 _ T1 c1 ltac:(lia) Child Found1 Next) as (T2 & w & b & mid & Suffix & Hold & Behind & Finish & Rest1).
   destruct (rest_list i _ b _ mid ltac:(lia) Rest1 Behind) as (L & Back & End).
   exists T2,w,L,mid. exact (conj Suffix (conj Hold (conj Back (conj Finish End)))).
Qed.
End Tower.

Import row_tenth level_number pair_place root_row root_date_index.
(* The machine src is in level n+4, just before the last turn of the root. The contact row has made its ten visits and
   every row stands at its deadline. Behind the root one list holds the n rows above it, then come the contact row
   with its numbers w and the suffix, and Tail holds of the size of the suffix. *)
Definition atLast o n (Tail:nat->Prop) src := let k:=level n in let T:=size_costs.PL k (2+n) in let q:=row_turns.lastTurnO o k in
 exists R w b,suffix_cross.tailAt Tail R /\ word_older.holdAt T w /\ behindRow o n q 1 b /\ rests o n q 0 (freeAtO o (S n)) b (tapeZ T w R) src.
(* From the root at its date 0 to its last turn, for either origin and any word behind the loose row in front. The root
   enters as an ordinary row. *)
Theorem to_last (o:bool) n e s i top r (Tail:nat->Prop) src :
 let k:=level n in let C:=Pnx (upperP k) in let W:=size_costs.PL k (2+n) in let E:=farE k e n in
 e+n+8<=C /\ C+10<=2*e -> 2*W+7<=s /\ s+7<=Pnx W ->
 E+3<=i -> farPays o r (S W) E top s ->
 (forall x,s+Pnx W+2<=x<=s+Pnx W+6 -> Tail x) ->
 (exists c,src -[tm]->+ c /\ root_free.registerAt o n e i top r c) ->
 exists dst,src -[tm]->+ dst /\ atLast o n Tail dst.
Proof.
 intros k C W E Size Wide Cap Far Fits (c & To & h & u & T & (Space & Height) & Seed & Held & Start).
 assert (Lv:k=n+4) by (unfold k,level;lia). assert (K:4<=k) by lia.
 destruct (life o n _ (proj1 (cut_root.root_dates o k K)) e Size s Wide (root_turn.kept i top (root_turn.behind o r)) (root_free.rear_turns o r i top E Cap)
   ltac:(intros T0 (g0 & Top0 & Money0 & Store0);apply row_tenth.leaf_answers;intros l src0 (I & B & Mid & Mass & Hold);rewrite <-Store0 in Hold;
     exact (Far g0 I B l src0 (conj (root_turn.cross_budget _ _ _ Cap Money0) (inj_le _ _ Top0)) Mid Mass Hold))
   n 0 u _ T c eq_refl (root_row.root_serves o (S n) _ (row_after_cut.root_budget o n)) (conj Seed (ex_intro _ h (conj Space (conj Height Held)))) Start)
   as (T1 & w & b & dst & (s1 & x & Suffix & p & Near & Join) & Hold & Behind & Finish & Rest).
 exists dst. split;[exact (progress_trans _ _ _ _ To Finish)|].
 exists T1,w,b. split;[|exact (conj Hold (conj Behind Rest))].
 exists s1,x. split;[exact Suffix|]. apply Fits. change (dP (stack_tower.tier (level n) (S n))) with W in Join. lia.
Qed.
End stack_tower.
