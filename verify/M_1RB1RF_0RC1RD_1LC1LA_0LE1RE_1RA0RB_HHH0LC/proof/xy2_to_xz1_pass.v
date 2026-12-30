(* 9 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle e108_to_xv8_fall e110_to_e766_turn e122_to_i44_rear e131_to_f79_base e134_to_i06_rear
 e221_to_e308_gate e225_to_e226_exit e235_to_x75_room e237_to_xx0_contact e270_to_e615_leaf e27_to_e38_up e311_to_e525_entry e318_to_i23_rows e35_to_e702_origin e37_to_e127_toti
 e38_to_e239_charge e39_to_w48_pow e415_to_e415_join e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen e495_to_e498_short e556_to_i44_tape e573_to_e601_four e595_to_e595_mass e623_to_w03_size e702_to_xd9_head
 e724_to_xv5_poly e726_to_xu2_inst e764_to_ya6_gone e768_to_ya5_kstop e772_bounds_to_bounds e774_to_e775_base e774_to_xu9_res e9_to_e16_pi ex1_to_ya1_cond
 ex4_to_xp0_read ex6u_to_xz5_up exi_to_xx3_fit exv_to_exv_dates exv_to_zg_exit f10_to_f10_stage f57_to_xw7_clock f80_to_xv9_deep h17_to_x17_mark h42_to_xg2_three h95_to_xx3_read
 xb1_to_xy3_scan xe2_to_xy4_adic xw4_to_xw4_even xx3_to_yb1_mslot xy4_to_xz6_num.
From L3 Require lin3w11_mass lin3xy2_tape lin3xy4_cell lin3xz3_band.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3zg_deck.
(* An untied row priced between AP and the toll, on any deck: one theorem for the rows of pinch, fold, line and child.
   deckBase d r u : what is asked of the deck d, base r, date u;   deckTop d r u f : the same floor f for the even band and for prices from 8.67 X on.
   nearReads  : a slot read by either register (head digit x0), exit f from FE and FV, f1 from F1.   over_slot : the row's turn leaves such a slot.
   slotGiven : such a slot with its readings.   Prices up to AP: lin3zg_free. *)
Import lin3r_rules lin3b2_rle lin3e41_tow lin3e20_zone lin3e227_upper lin3e573_order lin3e570_row lin3e659_bound lin3e93_sweep lin3xy2_tape.
Local Notation AP := lin3e9_unit.AP.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation returnFields := lin3e729_caller.returnFields.
Record deckBase d r (u:nat) : Prop := {
 k_reg : lin3e42_fast.RegA (dP d); k_plain : lin3e725_tag.plainRow d r;
 k_ready : lin3e729_row.readyRow d r u; k_date : 13<=u; k_money : (dM d<rowPrice d r u)%Z;
 k_fund : forall a,a<u -> rowFund d r a; k_clear : lin3f56_lean.clearOK d r (S u);
 k_wind : lin3xu2_seed.windowed (dP d) (dh d) (rowPrice d r u) }.
Definition deckTop d r (u f:nat) : Prop := dh d<f /\ lin3xz3_num.adicAt (dP d) f (rowPrice d r u).
Lemma k_early d r u (H:deckBase d r u) a : 1<=a<u ->
 lin3e722_price.earlyPrice (dP d) (rowPrice d r a).
Proof. exact (lin3i12_fee.basic_early _ _ _ _ (k_plain _ _ _ H) (k_fund _ _ _ H)). Qed.
Definition nearReads P S0 f f1 : Prop := forall mg,rOK mg -> rOK (mg+1) -> forall x0,x0<=1 -> lin3xu3_core.eRead x0 P mg f S0 /\ lin3xu3_core.f1Read x0 P mg f1 S0.
Definition slotGiven d r (u:nat) : Prop :=
 exists S0 f f1,turnsTo d r u S0 /\ nearReads (dP d) S0 f f1.
Section Row.
Variables (d:ldat) (r:Z) (u:nat).
Hypothesis H : deckBase d r u.
Local Notation P := (dP d).
Local Notation y := (rowPrice d r u).
Local Notation X := (4^Z.of_nat (dP d))%Z.
Hypothesis Tl : (y<tollL P)%Z.
Let Rd := k_ready _ _ _ H.
Let U13 := k_date _ _ _ H.
Lemma core : lin3zg_row.rowCore d r u.
Proof.
 exact (conj (k_reg _ _ _ H) (conj (k_plain _ _ _ H)
   (conj Rd (conj (Nat.le_trans 12 13 _ (Nat.le_succ_diag_r _) U13) Tl)))).
Qed.
Let Big : 976<=P := proj1 (proj1 (k_reg _ _ _ H)).
Lemma unpaid_marker : wideMarker d r u=u/2.
Proof.
 pose proof (proj1 (k_plain _ _ _ H)) as V. pose proof Rd as (_ & Rp & _).
 exact (lin3xw4_visit.mark_half d r u V Rp Tl).
Qed.
(* Replacing a slot consumes its first turn. From the next date
   onward the same row argument applies to both heads. *)
Theorem slot_read S0 f f1 m b : nearReads P S0 f f1 -> u<m ->
 lin3xy0_link.lastOK d r m b ->
 lin3xy0_link.rowLaw d r u m (S u) b S0 f f1.
Proof.
 intros Read L Last.
 pose proof (lin3e725_tag.emitted_tags d r u (k_plain _ _ _ H)) as Fit.
 rewrite unpaid_marker in Fit.
 refine (lin3xy0_link.read_slot d r u m (S u) b S0 f f1 (4*P+13) (4*P+13)
   ltac:(lia) ltac:(lia) ltac:(lia) L Fit _ (fun _=>Last) _ _ _).
 - pose proof (k_plain _ _ _ H) as Pl. pose proof (k_clear _ _ _ H) as Cl.
   pose proof Rd as (Rate & Rp & Li & _).
   intros _. refine (conj Pl (conj Rp (conj Li (conj Cl _)))).
   exact (conj Rate (lin3zg_row.keep_x d r u core (k_money _ _ _ H))).
 - unfold lin3xy0_link.credit. replace (S u-u) with 1 by lia. lia.
 - unfold lin3xy0_link.credit. replace (S u-u) with 1 by lia. lia.
 - intros c mg R0 R1. exact (Read mg R0 R1 (lin3f80_f55_rows.head c)
     ltac:(destruct c;cbn [lin3f80_f55_rows.head];lia)).
Qed.
Theorem given S0 f f1 : turnsTo d r u S0 -> nearReads P S0 f f1 -> slotGiven d r u.
Proof. intros Tn Re. exists S0,f,f1. exact (conj Tn Re). Qed.
(* ---- the leaning slot: an odd date, or a price from 8.67 X on *)
Variable fb : nat.
Hypothesis Top : deckTop d r u fb.
Hypothesis Mi : (AP P<y)%Z.
Section Lean.
Hypothesis Ev : u mod 2=0 -> (867*X<=100*y)%Z.
Lemma lean_given : slotGiven d r u.
Proof.
 pose proof (k_plain _ _ _ H) as Pl. pose proof (proj1 Pl) as V.
 pose proof (lin3e729_row.lands _ _ _ V Rd) as Du. pose proof Rd as (_ & Rp & Li & Mk).
 pose proof (proj2 Top) as Ad.
 pose proof (lin3zg_row.slot_ok d r u core Mi Ev (k_early _ _ _ H) fb (proj1 Ad)) as Sl.
 destruct (returnFields d r u) as [[[j G] a] b] eqn:Fields. destruct Sl as (Rest & W).
 destruct (lin3xx4_read.lean_visit d r u (u/2) fb G a b Pl Rp (lin3xw4_visit.half u)
   (fun i I=>Du u i (le_n _) (Nat.lt_le_incl _ _ I)) Li (Mk u (u/2) (le_n _) (le_n _))
   (conj Mi Tl) Ad Rest W) as (S0 & Turn & Read).
 refine (given S0 (lin3xx4_read.exitFront false a b) (lin3xx4_read.exitFront true a b) _ _).
 - intros T z j' G' a' b' Rt EF. rewrite Fields in EF. injection EF as <- <- <- <-.
   exact (Turn (proj1 (lin3e732_parent.clock_keep d r u z T (proj1 Rt))) T).
 - intros mg R0 R1 x0 X01.
   assert (Both:forall side,lin3xv7_root.rowRead side x0 P mg (lin3xx4_read.exitFront side a b) S0).
   { intro side. destruct (Read x0 mg X01 R0 R1 side) as (n & (_,U) & R).
     exact (lin3xu3_core.exact_read _ x0 n P mg _ S0 U R). }
   exact (conj (Both false) (Both true)).
Qed.
End Lean.
(* ---- every price from AP to the toll *)
Theorem over_slot : slotGiven d r u.
Proof.
 destruct (Z_lt_ge_dec (100*y) (867*X)) as [B|B];[destruct (Nat.eq_dec (u mod 2) 0) as [E|O]|].
 - destruct Top as (B1 & B2).
   pose proof (k_plain _ _ _ H) as Pl. pose proof (proj1 Pl) as V.
   pose proof (lin3e729_row.lands _ _ _ V Rd) as Du.
   destruct Rd as (_ & Rp & Li & Mk).
   destruct (lin3xw4_even.slot_fee d r u (conj core (conj E (k_early _ _ _ H))))
     as (js & g & b & Fields & Ok).
   assert (U9:(y<=9*X)%Z) by (pose proof (lin3e774_residue.scale_pos P) as Pos;unfold lin3e774_residue.scale in Pos;lia).
   destruct (lin3xz3_band.high_visit d r u (u/2) fb g b _ _
     Pl ltac:(apply Nat.div_lt;lia) (k_reg _ _ _ H) (k_wind _ _ _ H) B2 B1
     (lin3xw4_visit.row_scan d r u V Rp Du Li Mk)
     (conj Mi U9) Ok) as (S0 & Fr & Turn & Read).
   refine (given S0 Fr Fr _ _).
   + intros T z j G a c _ EF. rewrite EF in Fields. injection Fields as -> -> -> ->. exact (Turn T).
   + intros mg R0 R1 x0 X01.
     assert (Both:forall side,lin3xv7_root.rowRead side x0 P mg Fr S0).
     { intro side. destruct (Read x0 mg X01 R0 R1 side) as (n & (_,U) & R).
       exact (lin3xu3_core.exact_read _ x0 n P mg Fr S0 U R). }
     exact (conj (Both false) (Both true)).
 - exact (lean_given (fun E=>False_ind _ (O E))).
 - exact (lean_given (fun _=>Z.ge_le _ _ B)).
Qed.
End Row.
End lin3zg_deck.

Module lin3xz1_plain.
(* A plain date one before the end. When the date is odd, its one saved
   marker precedes a crossed slot. Both register heads see the same slot. *)
Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e227_upper lin3e714_train lin3e729_slots lin3i03_meter lin3f27_link lin3xu3_core lin3ze2_plain lin3v23_rowt.
Local Notation AP := lin3e9_unit.AP.
Local Notation taggedGap := lin3e715_saved.taggedGap.
Local Notation gapAt := lin3e657_gap.gapAt.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation crossOf := lin3w36_row.crossOf.
Local Notation lowFront := lin3xe2_row.lowFront.
Definition plainDate d r (x:nat) : Prop :=
 lin3zg_row.rowCore d r x /\ (rowPrice d r x<=AP (dP d))%Z /\
 forall a,1<=a<x -> lin3e722_price.earlyPrice (dP d) (rowPrice d r a).
Definition oddF1 (x:nat) : lin3f27_link.front := if x mod 4 =? 1 then FE else F1.
Section Plain.
Variables (d:ldat) (r:Z) (x:nat).
Hypothesis H : plainDate d r x.
Local Notation P := (dP d).
Local Notation y := (rowPrice d r x).
Lemma facts : 976<=P /\ P mod 4=0 /\ (2<=dlam d)%Z /\ (0<=y)%Z.
Proof.
 pose proof (proj1 H) as (R & Pl & (L & _) & _).
 split;[exact (proj1 (proj1 R))|]. split;[exact (proj1 (proj2 Pl))|].
 split;[lia|exact (lin3e729_row.price_nonneg d r x (proj1 Pl))].
Qed.
Lemma own_gap : taggedGap P (gapAt d r (S x) (x/2)).
Proof.
 destruct facts as (Big & D4 & _ & Y0). pose proof H as ((R & Pl & _ & X12 & _) & Cap & _).
 unfold gapAt. replace (S x-1) with x by lia. apply lin3e715_saved.tagged_price;[exact (proj1 R)|exact D4| |exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia))].
 exact (conj Y0 Cap).
Qed.
(* ---- an odd date *)
Definition oddSlot (T:list run) : list run := trailRuns [gapAt d r (S x) (x/2)] (slotRuns P (crossOf d r x) T).
Section Odd.
Hypothesis Od : x mod 2=1.
Lemma odd_slot : readable P (crossOf d r x) /\
 botFront FE (crossOf d r x)=lowFront x /\ botFront4 F1 (crossOf d r x)=oddF1 x.
Proof.
 destruct facts as (Big & D4 & L2 & Y0). pose proof H as ((R & Pl & _ & X12 & _) & Cap & Pay).
 unfold crossOf,lowFront,oddF1. destruct (lin3v18_slot.odd_phase x ltac:(lia) Od) as (j & [E|E]).
 - pose proof (lin3v18_slot.cross_none d r j R D4 L2 y ltac:(rewrite <-E;exact Pay) (conj Y0 Cap)) as C. rewrite <-E in C.
   replace (x mod 4) with 1. 2:{ rewrite E. unfold lin3e565_seed.thirdDate. replace (9+4*j) with (1+(2+j)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity. }
   destruct (lin3e729_caller.returnFields d r x) as [[[n G] a] [g|]].
   + discriminate (proj2 C).
   + split;[exact C|split;reflexivity].
 - pose proof (lin3v18_slot.cross_word d r j R D4 L2 y ltac:(rewrite <-E;exact Pay) (conj Y0 Cap)) as C. rewrite <-E in C.
   replace (x mod 4) with 3. 2:{ rewrite E. unfold lin3e565_seed.thirdDate. replace (9+4*j+2) with (3+(2+j)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity. }
   destruct (lin3e729_caller.returnFields d r x) as [[[n G] a] [g|]].
   + split;[exact C|split;reflexivity].
   + discriminate (proj2 C).
Qed.
Theorem odd_reads : lin3zg_deck.nearReads P oddSlot (lowFront x) (oddF1 x).
Proof.
 intros mg R R1 z Z1. destruct facts as (Big & _). destruct odd_slot as (Sl & <- & <-).
 pose proof (read_E z mg P _ Z1 R R1 ltac:(lia) Sl) as E.
 pose proof (read_F1 z mg P _ Z1 R R1 ltac:(lia) Sl) as F.
 pose proof (Forall_cons _ own_gap (Forall_nil _)) as Tg.
 assert (Read:forall fr q a s, q<=a<=S q -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q ->
   q+(4*P+13)<=limit P -> at0 z mg P fr a s ->
   exists o l e w,StepM s o l e /\
    at0 z (mg+1) (Pnx P) (edgeF (botFront FE (crossOf d r x)) (botFront4 F1 (crossOf d r x)) fr) w e /\
    q<=w+1 /\ w<=q+(4*P+13) /\ forall T,den (oddSlot T) 0inf=o (den T 0inf)).
 { intros fr q a s A Lo Hi B. pose proof (gapAdj_le fr 1).
   destruct (prefix z mg P [gapAt d r (S x) (x/2)] 1 _ _ _ fr a s _ _
     ltac:(lia) ltac:(lia) eq_refl Tg E F R ltac:(unfold Pnx in Lo;lia)
     ltac:(lia) ltac:(lia) B) as (o & l & e & w & Run & At & W & Y & D).
   exists o,l,e,w. split;[exact Run|]. split;[exact At|]. split;[lia|]. split;[lia|exact D]. }
 split;intros q s Lo Hi A.
 - destruct A as [A|A];[exact (Read FE q q s ltac:(lia) Lo Hi A)|exact (Read FV q (S q) s ltac:(lia) Lo Hi A)].
 - exact (Read F1 q q s ltac:(lia) Lo Hi A).
Qed.
End Odd.
End Plain.
End lin3xz1_plain.

Module lin3xz1_spent.
(* At 2 mod 4 the spent visit leaves an older word. Its first arrival is
   always F1. From F1 itself the word exits at FV. *)
Import lin3e41_tow lin3e570_row lin3e767_fund lin3e729_slots lin3f27_link lin3ze2_plain lin3xu3_core.
Section Spent.
Variables (d:ldat) (r:Z) (x:nat).
Hypothesis H : lin3xz1_plain.plainDate d r x.
Local Notation P := (dP d).
Definition fields : lin3e257_budget.fields := lin3f34_rows.paidFields (dP d) (rowPrice d r x) (slotFee d r x).
Theorem spent_reads : x mod 4=2 -> lin3zg_deck.nearReads P (slotRuns P fields) F1 FV.
Proof.
 intros M4 mg R0 R1 z Z1. pose proof H as ((R & Pl & _ & X12 & Tl) & _ & early).
 pose proof (lin3xz1_plain.facts d r x H) as (Big & _ & L2 & _).
 assert (Sl:readable P fields).
 { split;[exact (lin3xf4_slot.spent_even d r x Pl R L2 early X12 M4 Tl)|reflexivity]. }
 split.
 - exact (read_more _ z (3*P+9) (3*P+12) (4*P+13) (4*P+13) P mg _ _ ltac:(lia) ltac:(lia)
           (read_E z mg P fields Z1 R0 R1 ltac:(lia) Sl)).
 - exact (read_more _ z (3*P+9) (3*P+12) (4*P+13) (4*P+13) P mg _ _ ltac:(lia) ltac:(lia)
           (read_F1 z mg P fields Z1 R0 R1 ltac:(lia) Sl)).
Qed.
End Spent.
End lin3xz1_spent.

Module lin3xz6_carry.
(* At a 0 mod 4 carry the slot is just the initial gap of the next block.
   Both registers can read it, independently of the remaining turns. *)
Import lin3e41_tow lin3e20_zone lin3e93_sweep lin3e565_tail lin3e565_seed lin3e570_row lin3e570_slots lin3f27_link.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation Pnx := lin3e20_zone.Pnx.
Local Opaque p4 rowPrice feeAt.
Section Carry.
Variables (d:ldat) (r:Z) (x:nat).
Hypothesis H : lin3xz1_plain.plainDate d r x.
Hypothesis M4 : x mod 4=0.
Local Notation P := (dP d).
Local Notation y := (rowPrice d r x).
Local Notation t := (thirdDate (thirdLength x)).
Local Notation g := (feeAt d r t).
Local Notation gap := (lin3e768_pass.backGap P y g).
Hypothesis Ch : (15*lin3e772_index.chargeAt P y<=352*4^Z.of_nat P)%Z.
Lemma phase0 : x=t+3.
Proof. pose proof (proj1 H) as (_ & _ & _ & X12 & _). exact (lin3xi2_spent.date40 _ M4 X12). Qed.
Lemma gap_size : lin3e105_skel.rN gap=3 /\ (p4 P<=Z.of_N gap<=64*p4 (Pnx P))%Z.
Proof.
 pose proof H as ((Rg & Pl & _ & X12 & _) & _ & Early). destruct (lin3xz1_plain.facts d r x H) as (Big & D4 & _ & Y0). pose proof phase0 as Ph.
 assert (Ym:(y mod 4=3)%Z) by exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)).
 exact (lin3xv7_slot.edge_gap P _ _ y Rg D4 (Early (S t) ltac:(lia)) (Early (S (S t)) ltac:(lia)) Y0 Ym Ch).
Qed.
Theorem carry_reads x0 mg : x0<=1 -> rOK mg -> rOK (mg+1) -> lin3xu3_core.eRead x0 P mg FE (trailRuns [gap]) /\ lin3xu3_core.f1Read x0 P mg F1 (trailRuns [gap]).
Proof.
 intros X01 R0 R1. destruct (lin3xz1_plain.facts d r x H) as (Big & _). destruct gap_size as (Gr & Gb). split.
 all: apply (lin3xu3_core.exact_read _ x0 1);[lia|];intros q s Q U A.
 - exact (lin3xx3_fit.gap_step false x0 mg P gap 3 q s R0 ltac:(lia) Gr Gb Q ltac:(lia) A).
 - exact (lin3xx3_fit.gap_step true x0 mg P gap 3 q s R0 ltac:(lia) Gr Gb Q ltac:(lia) A).
Qed.
End Carry.
End lin3xz6_carry.

Module lin3zg_free.
(* Every unpaid row but the carrying one, on any deck: one theorem for the rows of pinch, fold, line and child, at any distance from the deadline.
   carries d r u     : date 0 mod 4 and 15 A <= 352 X, A the charge of the row's price: the only unpaid row that asks for a visit of the row above.
   freeRow gives deckBase, deckTop and clearance of the fee at the two preceding dates.
   free_slot         : price under the toll: the row's turn leaves a slot that both registers read (lin3zg_deck.slotGiven), or the row carries.
   low_slot uses lin3zg_deck.deckBase and fee clearance for prices up to AP. An odd date passes the slot back (odd_turns).
    At an even date with 15 A > 352 X the word falls down strip 0 or 1 (deep_given). With 15 A <= 352 X a date 2 mod 4 sells the gap (spent_turns) and a date 0 mod 4 carries.
   train : the price of a row with 15 A <= 352 X has a good start (middle_good, from the window). *)
Import lin3r_rules lin3e41_tow lin3e20_zone lin3e227_upper lin3e573_order lin3e570_row lin3e93_sweep lin3xy2_tape.
Local Notation AP := lin3e9_unit.AP.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation returnFields := lin3e729_caller.returnFields.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation scale := lin3e774_residue.scale.
Local Notation slotGiven := lin3zg_deck.slotGiven.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Definition clearAt d r u :=
 lin3xy4_cell.clearFee (dP d) (rowPrice d r u) (rowPrice d r (u-2)) (rowPrice d r (u-1)).
Definition carries d r (u:nat) : Prop := (rowPrice d r u<=AP (dP d))%Z /\ u mod 4=0 /\ (15*chargeAt (dP d) (rowPrice d r u)<=352*4^Z.of_nat (dP d))%Z.
Record freeRow d r (u fb:nat) : Prop := {
 f_base : lin3zg_deck.deckBase d r u;
 f_top : lin3zg_deck.deckTop d r u fb;
 f_clear : clearAt d r u
}.
Theorem middle_good P h y : lin3xu2_seed.windowed P h y -> lin3e774_residue.middle P y -> lin3e774_land.good P h (lin3e774_residue.startT P y).
Proof.
 intros W Mi. pose proof (proj1 (proj1 W)) as Size. destruct (lin3e774_residue.scale_div (S (S h)) P ltac:(lia)) as (v & V).
 assert (Rs:lin3xu2_seed.reseed P h y (lin3e774_residue.startT P y)) by (exists (-16*v)%Z;unfold lin3e774_residue.startT,lin3e775_seed.lowStart;rewrite V;ring).
 destruct (lin3xu2_seed.window_seed P h y _ W Rs) as (D & G). apply G. destruct Mi as (Lo & Hi).
 assert (A:lin3e774_clock.clock P (lin3e774_residue.startT P y) 0 P (lin3e774_residue.startT P y)) by (apply lin3e774_clock.first_clock;unfold lin3e774_residue.startT;lia).
 destruct (Z_le_gt_dec 0 (lin3e774_residue.startT P y)) as [X|X];[exact X|exfalso].
 pose proof (lin3e774_clock.far_enough _ _ _ _ _ _ D A ltac:(lia) ltac:(lia)) as Fe. unfold lin3e774_residue.startT,lin3e774_residue.marginSize in *. lia.
Qed.
Section Low.
Variables (d:ldat) (r:Z) (u:nat).
Hypothesis H : lin3zg_deck.deckBase d r u.
Local Notation P := (dP d).
Local Notation y := (rowPrice d r u).
Local Notation X := (4^Z.of_nat (dP d))%Z.
Let RA := lin3zg_deck.k_reg _ _ _ H.
Let Pl := lin3zg_deck.k_plain _ _ _ H.
Let U13 := lin3zg_deck.k_date _ _ _ H.
Let Early := lin3zg_deck.k_early _ _ _ H.
Let Win := lin3zg_deck.k_wind _ _ _ H.
Let Y0 := lin3e729_row.price_nonneg d r u (proj1 Pl).
Let Rd := lin3zg_deck.k_ready _ _ _ H.
Let V := proj1 Pl.
Let Du := lin3e729_row.lands _ _ _ V Rd.
Theorem train : (15*chargeAt P y<=352*X)%Z -> lin3e774_inside.trainPrice d y.
Proof. intro Ch. exact (conj Y0 (conj Ch (middle_good _ _ _ Win))). Qed.
Hypothesis Tl : (y<tollL P)%Z.
Hypothesis Cap : (y<=AP P)%Z.
Theorem low_plain : lin3xz1_plain.plainDate d r u.
Proof. exact (conj (lin3zg_deck.core _ _ _ H Tl) (conj Cap Early)). Qed.
(* ---- an odd date *)
Local Notation given := (lin3zg_deck.given d r u).
Theorem odd_turns : u mod 2=1 -> turnsTo d r u (lin3xz1_plain.oddSlot d r u).
Proof.
 intros Od T z j G a b (Pres & View & Tail) EF. pose proof Rd as (_ & Rp & Li & Mk). rewrite EF in View.
 destruct (lin3e766_view.odd_base d r u ltac:(lia) Od) as (j1 & G1 & b1 & E1). rewrite E1 in EF. injection EF as -> -> <- ->.
 destruct (lin3e766_turn.spare_room _ _ _ _ _ _ _ V Pres View) as (Mn & Rm). pose proof (lin3e732_parent.clock_keep d r u z T Pres) as Old.
 destruct (lin3e766_turn.spare_turn d r u G (runsB P b T) V Rp Du Li Mk (proj1 Old) Mn Rm (conj (lin3zg_deck.k_money _ _ _ H) Tl)) as (w & Y & Act & Kp).
 exists w,Y. split.
 - refine (lin3v09_root.walk_tail P _ _ T _ (runsB P b T) _ _ _ Act). cbn [runsZ]. rewrite !lin3e323_base.split_trail. reflexivity.
 - unfold lin3xz1_plain.oddSlot,lin3w36_row.crossOf. rewrite E1. change (valueAt d r u (u/2)) with y in Kp.
  rewrite (lin3w36_row.cross_shape d r u b T Cap j G) in Kp. exact Kp.
Qed.
Lemma odd_given : u mod 2=1 -> slotGiven d r u.
Proof.
 intro Od. exact (given _ _ _ (odd_turns Od) (lin3xz1_plain.odd_reads d r u low_plain Od)).
Qed.
(* ---- a date 2 mod 4, 15 A <= 352 X *)
Section Two.
Hypothesis M4 : u mod 4=2.
Hypothesis Ch : (15*chargeAt P y<=352*X)%Z.
Lemma two_date : u=S (lin3e565_seed.thirdDate (thirdLength u)).
Proof. unfold lin3e565_tail.thirdLength,lin3e565_seed.thirdDate. pose proof (Nat.div_mod u 4 ltac:(lia)). pose proof (Nat.div_mod (u-9) 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (u-9) 4 ltac:(lia)). lia. Qed.
Lemma two_room : (lin3e34_tr.MRof P y<=Z.of_N (lin3e767_fund.slotFee d r u)-4)%Z.
Proof.
 pose proof Rd as (L & _). assert (L2:(2<=dlam d)%Z) by lia. pose proof two_date as Eu. set (h:=thirdLength u) in *.
  unfold lin3e565_seed.thirdDate in Eu.
 assert (Rc:lin3e288_reserve.rich P (lin3e566_stream.rowGap d r h)).
 { apply (lin3zg_row.token_big d _ (proj1 RA)).
   apply (lin3i49_form.token_row d r h RA (proj1 (proj2 Pl)) L2).
   intros a Ha. unfold lin3e565_seed.thirdDate in Ha. apply Early;lia. }
 destruct (Early (lin3e565_seed.thirdDate h) ltac:(unfold lin3e565_seed.thirdDate;lia)) as (Q0 & _).
 unfold lin3e767_fund.slotFee. cbv zeta. fold h. apply (lin3e772_rich.full_paid P _ _ _ RA Rc Q0). unfold lin3e772_index.chargeAt in Ch. change (rowPrice d r u) with y. lia.
Qed.
Theorem spent_turns : turnsTo d r u (lin3e729_slots.slotRuns P (lin3xz1_spent.fields d r u)).
Proof.
 intros T z j G a b (Pres & View & _) EF.
 pose proof Rd as (_ & _ & _ & Mk).
 pose proof (lin3e767_fund.phase_one d r u two_date) as F.
 pose proof (proj2 Pres) as Stock. unfold lin3e558_quiet.stocked in Stock.
 rewrite View,F in Stock. rewrite F in EF. injection EF as <- <- <- <-.
 eexists _,T. split.
 - exact (lin3e774_walk.train_walk d r u z _ T V Du Mk Pres (train Ch) (proj1 (proj2 Stock)) two_room).
 - split.
   + rewrite <-(lin3zg_deck.unpaid_marker _ _ _ H Tl). exact (proj1 (proj2 (lin3e664_prefix.usable d r u V))).
   + cbn [runsZ]. rewrite lin3e323_base.split_trail. reflexivity.
Qed.
Lemma two_given : slotGiven d r u.
Proof.
 exact (given _ F1 FV spent_turns (lin3xz1_spent.spent_reads d r u low_plain M4)).
Qed.
End Two.
(* ---- an even date, 15 A > 352 X *)
Lemma deep_given : u mod 2=0 -> (352*X<15*chargeAt P y)%Z -> clearAt d r u -> slotGiven d r u.
Proof.
 intros Ev Lo Clear.
 assert (Even:lin3xw4_even.evenRow d r u).
 { exact (conj (lin3zg_deck.core _ _ _ H Tl) (conj Ev Early)). }
 destruct (lin3xw4_even.slot_fee d r u Even) as (js & g & b & Fields & Ok).
 destruct (lin3xy4_cell.low_visit d r u (u/2) g b _ _ Pl
   ltac:(apply Nat.div_lt;lia) RA Win (lin3xw4_visit.short_scan d r u V Du Cap)
   Cap Lo Ok Clear) as (B & Turn & Read).
 refine (given B (lin3xv7_root.endF b) (lin3xv7_root.endF b) _ _).
 - intros T z j G a c _ EF. rewrite EF in Fields. injection Fields as -> -> -> ->. exact (Turn T).
 - intros mg R0 R1 x0 X01.
   pose proof (lin3xv7_root.read_bound _ _ _ _ b X01 (Read x0 mg X01 R0 R1)) as Both.
   exact (conj (Both false) (Both true)).
Qed.
Theorem low_slot : clearAt d r u -> slotGiven d r u \/ carries d r u.
Proof.
 intro Ap. pose proof (Nat.div_mod_eq u 4). pose proof (Nat.div_mod_eq u 2). pose proof (Nat.mod_upper_bound u 4 ltac:(lia)). pose proof (Nat.mod_upper_bound u 2 ltac:(lia)).
 destruct (Nat.eq_dec (u mod 2) 1) as [Od|Ev];[left;exact (odd_given Od)|]. destruct (Z_lt_ge_dec (352*X) (15*chargeAt P y)) as [Lo|Ch];[left;exact (deep_given
  ltac:(lia) Lo Ap)|].
 destruct (Nat.eq_dec (u mod 4) 2) as [M|M];[left;exact (two_given M (Z.ge_le _ _ Ch))|right]. split;[exact Cap|]. split;[lia|exact (Z.ge_le _ _ Ch)].
Qed.
End Low.
Theorem carry_read d r u : lin3zg_deck.deckBase d r u ->
 (rowPrice d r u<tollL (dP d))%Z -> carries d r u ->
 lin3zg_deck.nearReads (dP d) (trailRuns [lin3e768_pass.backGap (dP d) (rowPrice d r u)
   (lin3e570_slots.feeAt d r (lin3e565_seed.thirdDate (thirdLength u)))]) lin3f27_link.FE F1.
Proof.
 intros H Tl (Cap & M4 & Ch) mg R0 R1 x X.
 exact (lin3xz6_carry.carry_reads d r u (low_plain d r u H Tl Cap) M4 Ch x mg X R0 R1).
Qed.
Theorem free_slot d r u fb : freeRow d r u fb -> (rowPrice d r u<tollL (dP d))%Z -> slotGiven d r u \/ carries d r u.
Proof.
 intros H Tl. pose proof (f_base _ _ _ _ H) as B. destruct (Z_lt_ge_dec (AP (dP d)) (rowPrice d r u)) as [Mi|Mi];[left;exact (lin3zg_deck.over_slot _ _ _ B
  Tl _ (f_top _ _ _ _ H) Mi)|].
 exact (low_slot _ _ _ B Tl (Z.ge_le _ _ Mi) (f_clear _ _ _ _ H)).
Qed.
Lemma elapsed_Z k j u t : lin3xw7_clock.dateOK k (S j) u -> u<=2*t+3 ->
 (Z.of_nat (k+j+11)<=2^Z.of_nat (S j)*Z.of_nat t)%Z.
Proof.
 intros D L. pose proof (proj1 (lin3xw7_clock.elapsed k (S j) u t D L)) as A.
 replace (k+j+11) with (k+S j+10) by lia. apply Nat2Z.inj_le in A.
 rewrite Nat2Z.inj_mul,Nat2Z.inj_pow in A. exact A.
Qed.
(* The lower bound on u already suffices at the earlier fee date.
   The same estimate covers the current price and its distance to the toll. *)
Theorem free_at k j d r u : 6<=k -> j+4<=k ->
 dlam d=lin3e39_inst.lamT (S j) -> dkap d=lin3e39_inst.kapT k (S j) -> dP d=lin3e38_lvl.PL k (S (S j)) ->
 lin3zg_deck.deckBase d r u -> dh d<lin3xz3_adic.floorR k j -> lin3xw7_clock.dateOK k (S j) u ->
 freeRow d r u (lin3xz3_adic.floorR k j).
Proof.
 intros K J El Ek Ep B H F.
 pose proof (proj1 (proj1 (lin3zg_deck.k_plain _ _ _ B))) as Ld.
 assert (Age:forall v,u<=v+3 ->
   (Z.of_nat (k+j+11)<=2^Z.of_nat (S j)*Z.of_nat (v-v/2))%Z).
 { intros v L. apply (elapsed_Z k j u _ F). pose proof (Nat.Div0.mul_div_le v 2). lia. }
 split;[exact B| |].
 - split;[exact H|].
   apply (lin3xz3_adic.value_adicAt k j (S j) (le_n _) K J d r u (u/2) Ld El Ek Ep).
   + apply Nat.Div0.div_le_upper_bound;lia.
   + apply Age;lia.
 - assert (Both:forall v,u<=v+3 ->
     (2^(16*(Z.of_nat k+Z.of_nat j+11)) | rowPrice d r v-lin3e39_inst.cT k (S j))%Z).
   { intros v L. exact (lin3xz3_adic.marked k j (S j) K J d r v (v/2) Ld El Ek
       ltac:(apply Nat.Div0.div_le_upper_bound;lia) (Age v L)). }
   unfold clearAt.
   refine (lin3xy4_cell.thin_none k j (S j) _ _ _ _ (le_n _) K J Ep _ (lin3zg_deck.k_reg _ _ _ B)).
   split;apply Both;lia.
Qed.
End lin3zg_free.

Module lin3xy4_gate.
(* A row may send one last visit before it starts returning. The two
   earlier rows, later profiles and the line use the same transfer. *)
Import lin3r_rules lin3e41_tow lin3e20_zone lin3e227_upper lin3e565_seed lin3e565_tail lin3e566_core lin3e570_row lin3e570_slots lin3e570_ready
 lin3e583_block lin3e573_land lin3e653_start lin3e672_lean lin3xy2_tape lin3e729_caller lin3e772_index
 lin3xu0_row lin3xu0_state lin3xx7_ready lin3xx7_slot lin3zg_deck.
Local Opaque rowPrice feeAt tollL childClock.
Lemma send_visit d r h u R U :
 let P:=dP d in let x:=rowPrice d r u in let t:=thirdDate h in
 deckBase d r u -> u=t+3 -> (x<tollL P)%Z ->
 (15*chargeAt P x<=352*4^Z.of_nat P)%Z ->
 (forall l,l<=h -> routePaid d r l) -> priceAccepts d r (S t) x ->
 walks (Pnx P) (childClock d r h) [] R [] U ->
 turnsOn d r u R (trailRuns [lin3e768_pass.backGap P x (feeAt d r t)] U).
Proof.
 intros P x t Bs E Low Ch Pay Win Child z j G a b (Pres & View & _) EF.
 pose proof (k_reg _ _ _ Bs) as Reg. pose proof (k_fund _ _ _ Bs) as F.
 pose proof (k_plain _ _ _ Bs) as Pl. pose proof (proj1 Pl) as V.
 pose proof (k_ready _ _ _ Bs) as Rd. pose proof (lin3e729_row.lands _ _ _ V Rd) as Du.
 destruct Rd as (_ & _ & _ & Mk).
 pose proof (wide_slot d r t u Reg (proj1 (proj2 (proj2 V))) E F Ch Win) as Sl.
 destruct (last_send d r h u Reg E Pay F (lin3e729_row.price_nonneg d r u V)) as [Room Sent].
 rewrite <-Sent in Child.
 pose proof (lin3e768_prior.phase_three d r u) as B. cbv zeta in B.
 assert (L:thirdLength u=h) by (rewrite E;exact (lin3i09_fee.third_len h 3 ltac:(lia))).
 rewrite L in B. specialize (B E).
 pose proof (proj2 Pres) as Stock. unfold lin3e558_quiet.stocked in Stock.
 rewrite View,B in Stock. rewrite B in EF. injection EF as <- <- <- <-.
 eexists _,U. split.
 - exact (lin3e774_pass.train_parent d r u z _ _ R [] U V Du Mk Pres (lin3zg_free.train _ _ _ Bs Ch)
     (proj2 Stock) Sl Room Child).
 - split.
   + rewrite <-(unpaid_marker _ _ _ Bs Low). exact (proj1 (proj2 (lin3e664_prefix.usable d r u V))).
   + cbn [runsZ]. rewrite lin3e323_base.split_trail. reflexivity.
Qed.

End lin3xy4_gate.

Module lin3xz1_state.
(* Every tie pays, whether or not the caller needs another visit. *)
Import lin3r_rules lin3e41_tow lin3e20_zone lin3e570_row lin3e565_tail lin3e570_ready lin3xy2_tape lin3e729_caller.
Local Notation FV := lin3f27_link.FV.
(* Stopping date and payments supplied by a row, before the caller asks for a slot. *)
Definition facts k q i d r u m :=
 lin3xw4_res.layout k i d /\ lin3xw7_clock.dateOK k (S i) u /\ lin3f59_rows.basicRow d r u /\
 u<=m /\ (u<m -> (dM d<rowPrice d r u)%Z) /\
 lin3w11_rows.account k q i d r /\
 (i+5=k -> u=49 /\ (u<m -> (lin3e227_upper.tollL (dP d)<=rowPrice d r u)%Z)) /\
 lin3x17_row.rowPrefix d (lin3w11_mass.massAt k q i) r (u-1).

(* The scaled mass at a visit gives both directions of the price
   test. The same proof reads the funded prefix and the unpaid stop. *)
Import lin3e653_start lin3e304_many lin3e39_inst.
Import lin3e588_cost lin3xk4_tight lin3h68_root.
Lemma at_stop o k m i :
 let c:=seedFactor o in let u:=stopAt k c m i in
 i+5<=k -> lin3xw7_top.dated k (stopAt k c m) ->
 facts k (rootPrice o k) i (rD k i) (rowValue o k i) u (dueAt k c m i).
Proof.
 intros c u I Dates. set (d:=rD k i). set (r:=rowValue o k i). set (q:=rootPrice o k).
 pose proof (factor_range o) as Range. fold c in Range. assert (C:(0<c)%Z) by lia.
 assert (Scale:(c*q=lin3e549_second.basePrice k)%Z).
 { unfold c,q. destruct o;[exact (lin3h32_rows.row_mass k 0 ltac:(lia))|exact (Z.mul_1_l _)]. }
 pose proof (lin3xw4_res.row_layout k i ltac:(lia)) as L. fold d in L.
 pose proof (lin3e648_mark.inward o k i ltac:(lia)) as Prefix.
 fold d r in Prefix.
 destruct (stop_spec k c m i) as (B & Stop & Paid). fold u in B,Stop,Paid.
 pose proof L as (_ & _ & Ep & Ec & _).
 pose proof (lin3w11_rows.row_account k q i d _ _ eq_refl eq_refl Prefix) as A.
 assert (Mass:forall t,
   (c*lin3e27_geo.vL (lamT (S i)) (kapT k (S i)) (rowPrice d r t)=worth k i t (t/2))%Z).
 { intro t. change (rowPrice d r t) with (lin3e573_order.valueAt d r t (t/2)).
   unfold worth,lin3w11_mass.massR. rewrite (A t _ (lin3w11_rows.half_le t)),<-Scale,lin3w11_mass.mass_scale. ring. }
 assert (Seen:forall t,(rowPrice d r t<=dM d <-> worth k i t (t/2)<c*threshold k (S i))%Z).
 { intro t. rewrite Ec,<-Mass,<-Z.mul_lt_mono_pos_l by exact C.
   exact (lin3e586_gain.price_strict _ (kapT k (S i)) _ _ (lin3e40_w4.lamT_ge (S i))). }
 pose proof (lin3xw3_low.date _ _ _ Dates I) as Date. fold u in Date.
 pose proof (lin3xw7_clock.date_low _ _ _ Date) as Start.
 pose proof (lin3ex6u_c_h50_bridge.fund_through _ _ _ _ Prefix (u-1)
   (proj2 (Seen (u-1)) (Paid (u-1) ltac:(lia)))) as Full.
 refine (conj L (conj Date (conj _ (conj B (conj _ (conj A (conj _ Full))))))).
 - split;[exact (proj1 (proj2 Full))|]. split;[exact (lin3f59_rows.plain_prefix k i _ _ _ ltac:(lia) Full)|].
   intros t T. exact (lin3ex6u_c_h50_bridge.rect_fund _ _ _ _ Full t ltac:(lia)).
 - intro H. apply Z.nle_gt. intro Low.
   exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ (proj1 (Seen u) Low) (Stop H))).
 - intro E. assert (Last:u=49).
   { pose proof (Dates i ltac:(lia)) as H. fold u in H.
     replace (k-4-i) with 1 in H by lia. change (4^1) with 4 in H. lia. }
   split;[exact Last|]. intro Early.
   assert (Base:k=5).
   { destruct i as [|i];[lia|]. pose proof (Dates i ltac:(lia)) as H.
     replace (k-4-i) with 2 in H by lia. change (4^2) with 16 in H.
     change (u<thirdLength (stopAt k c m i)) in Early. unfold thirdLength in Early.
     pose proof (Nat.Div0.mul_div_le (stopAt k c m i-9) 4). lia. }
   rewrite Ep. pose proof (lin3e40_w4.lamT_ge (S i)) as F.
   apply (proj2 (lin3e586_gain.price_order _ (kapT k (S i)) _ _ F)).
   apply (Z.mul_le_mono_pos_l _ _ _ C). rewrite Mass,Last.
   pose proof (lin3e698_toll.toll_bound _ _ _ (lin3e38_lvl.regPL k (S (S i)) ltac:(lia))
     F (lin3i23_rows.all_constant k (S i) ltac:(lia))) as T.
   refine (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ C) T) _).
   assert (Top:(16*16336*lin3e305_room.row_scale k (S i)<=worth k i 49 24)%Z).
   { replace i with 0 by lia. rewrite Base. exact (lin3xw9_base.initial_price 5 49 (le_n _) lin3xw7_top.price_five). }
   refine (Z.le_trans _ _ _ _ Top).
   rewrite Z.mul_assoc,(Z.mul_comm c 16). apply Z.mul_le_mono_nonneg_r;[|lia].
   apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia].
Qed.

Local Notation atDate := lin3xy0_link.atDate.
(* A paid row keeps its slot. An unpaid row uses exactly one turn to
   install a new slot, possibly asking the child for an extra walk. *)
Definition placement d r u m cy a S0 :=
 (a=u /\ cy=false /\ S0=lin3e729_slots.slotRuns (dP d) (returnFields d r u)) \/
 (a=S u /\ u<m /\ (rowPrice d r u<lin3e227_upper.tollL (dP d))%Z /\
   forall R U,advance cy (Pnx (dP d)) (childClock d r (thirdLength u)) R U ->
     turnsOn d r u R (S0 U)).
Definition prepared d r u m b (Next:Prop) :=
 exists cy a S0 f f1,
   (cy=true -> Next /\ f<>FV /\ f1<>FV) /\
   placement d r u m cy a S0 /\
   lin3xy0_link.rowLaw d r u m a b S0 f f1.

(* The same one-step walk handles every turn after placement, from
   the first possible stopping date to the caller's last request. *)
Lemma resume d r u m cy a S0 A R U z c :
 placement d r u m cy a S0 -> a<=m ->
 (forall j,a<=j<m -> lin3xy0_link.stepAt d r u a S0 j) ->
 lin3i36_visit.visitsV (dP d) (rowIn d r) m A ->
 advance cy (Pnx (dP d)) (childClock d r (thirdLength u)) R U ->
 A R u z c -> returnedRow d r u z [] ->
 exists dst,c -[tm]->* dst /\ A (atDate d r u a S0 m U) m [] dst /\ (u<m -> c -[tm]->+ dst).
Proof.
 intros Born L More [Flex Walk] Child Start Rt.
 pose proof Rt as (Pres & View & Tail).
 pose proof (lin3e732_parent.clock_keep d r u z R Pres) as Old.
 rewrite View,Tail in Old. change (runsZ (Pnx (dP d)) [] R) with R in Old.
 assert (First:exists s,c -[tm]->* s /\ A (atDate d r u a S0 a U) a [] s /\ (u<a -> c -[tm]->+ s)).
 { unfold atDate,lin3e766_roll.afterPasses. rewrite Nat.sub_diag.
   destruct Born as [(-> & -> & ->)|(E & _ & _ & Turn)].
   - change (U=R) in Child. subst U.
     exists c. split;[constructor|]. split;[exact (Flex _ _ _ _ _ [] Start (proj2 Old))|lia].
   - subst a.
     destruct (returnFields d r u) as [[[j G] p] q] eqn:F.
     destruct (Turn R U Child z j G p q Rt F) as (w & Y & Act & Kept).
     assert (Eq:runsZ (dP d) z R=runsZ (dP d) [(lin3e594_prefix.passGaps d r u (u/2)++[G],p,q)] R).
     { rewrite (proj2 Old). cbn [lin3e729_slots.slotRuns runsZ]. rewrite lin3e323_base.split_trail. reflexivity. }
     destruct (Walk _ _ _ _ _ _ L (Flex _ _ _ _ _ _ Start Eq) Act) as (s & Path & Next).
     exists s. split;[exact (progress_evstep _ _ _ Path)|]. split;[exact (Flex _ _ _ _ _ [] Next (proj2 Kept))|auto]. }
 exact (lin3e716_iter.walk_interval A _ _ u a m (fun j=>atDate d r u a S0 j U) c Walk L
   (fun j J=>More j J U) First).
Qed.
End lin3xz1_state.

Module lin3xy2_rows.
(* Readiness follows from the common lower bound on the date. In
   particular it is available at a tied row before any turn is taken. *)
Import lin3r_rules lin3e41_tow lin3e20_zone lin3e570_row lin3e565_seed lin3e565_tail lin3e729_caller
 lin3e227_upper lin3xz1_state lin3e729_slots lin3f27_link.
Local Opaque rowPrice tollL lin3e570_slots.feeAt.
(* Four successive triplings pay a tied row on either stack. *)
Lemma tie d r u :
 8<=u -> lin3e725_tag.plainRow d r -> lin3e318_three.rapid d ->
 (4^Z.of_nat (dP d)<=4*lin3e573_order.valueAt d r u 0)%Z ->
 (lin3e227_upper.tollL (dP d)<=rowPrice d r u)%Z.
Proof.
 intros U Pl Rp Low. set (v:=lin3e573_order.valueAt d r u) in *.
 destruct (proj1 Pl) as (V & Sz & Capital & _).
 assert (Step:forall j,j<u -> (3*v j<=v (S j))%Z).
 { intros j J. unfold v. rewrite (lin3e717_cap.mark_across d r u j V J).
   pose proof (lin3f56_lean.old_value d r u j Pl Rp J). lia. }
 pose proof (Step 0 ltac:(lia)). pose proof (Step 1 ltac:(lia)).
 pose proof (Step 2 ltac:(lia)). pose proof (Step 3 ltac:(lia)).
 pose proof (lin3e573_order.mark_order d r u 4 u (u/2) V Capital
   ltac:(lia) (lin3w11_rows.half_le _) (le_n _) ltac:(apply Nat.div_le_lower_bound;lia)) as B.
 fold v in B. pose proof (lin3h78_wide.toll_form _ Sz). change (lin3e227_upper.tollL (dP d)<=v (u/2)%nat)%Z. lia.
Qed.

Section Row.
Variables (k i:nat) (d:ldat) (r:Z) (u m:nat) (b:bool) (Next:Prop).
Local Notation h := (thirdLength u).
Local Notation y := (rowPrice d r u).
Local Notation P := (dP d).
Hypothesis K : (y<tollL P)%Z -> i+6<=k /\ u<m.
Hypothesis I : i+5<=k.
Hypothesis Deck : lin3xw4_res.layout k i d.
Hypothesis Date : lin3xw7_clock.dateOK k (S i) u.
Hypothesis Basic : lin3f59_rows.basicRow d r u.
Hypothesis U : u<=m.
Hypothesis Stop : u<m -> (dM d<y)%Z.
Hypothesis Ze : (lin3e573_order.valueAt d r (m-1) 0<=lin3e9_unit.AP P)%Z.
Hypothesis Ask : b=true -> feeBound d r m.
Hypothesis Blocks : forall j,j<=h -> lin3e583_block.routePaid d r j.
Hypothesis Send : i+6<=k -> lin3zg_free.carries d r u ->
 lin3e573_land.priceAccepts d r (S (thirdDate h)) y /\ Next.

Let J : i+4<=k := ltac:(lia).
Let F49 := lin3xw7_clock.date_low _ _ _ Date.
Let Reg := proj1 Basic.
Let Pl := proj1 (proj2 Basic).
Let Fund := proj2 (proj2 Basic).
Lemma clear_at x : u<=x -> lin3f56_lean.clearOK d r x.
Proof.
 destruct Deck as (El & Ek & Ep & _).
 exact (lin3xw7_clock.clear_after d r k (S i) u x ltac:(lia) ltac:(lia) Ep El Ek Pl Date).
Qed.
Lemma ready : lin3e729_row.readyRow d r u.
Proof.
 destruct Deck as (El & _ & _ & _ & Dh & Ra & _ & Li & Co).
 split;[rewrite El;apply lin3e669_origin.turn_rate|]. split;[exact Ra|]. split;[exact Li|].
 exact (lin3e695_turn.marked_age d r u (S i) (proj1 (proj1 Pl)) Co El
   (lin3xw7_clock.age k (S i) u _ Dh Date)).
Qed.
Lemma final_mark : lin3xy0_link.lastOK d r m b.
Proof.
 destruct b.
 - exact (Ask eq_refl).
 - exact (lin3i43_root.pos_wide d r (m-1) ltac:(lia) Ze).
Qed.
Lemma free : 6<=k -> u<m -> lin3zg_free.freeRow d r u (lin3xz3_adic.floorR k i).
Proof.
 intros K6 L. pose proof Deck as (El & Ek & Ep & _ & Dh & _ & Seed & _).
 refine (lin3zg_free.free_at k i d r u K6 ltac:(lia) El Ek Ep _ _ Date).
 - refine (lin3zg_deck.Build_deckBase _ _ _ Reg Pl ready ltac:(lia) (Stop L)
     Fund (clear_at _ (Nat.le_succ_diag_r _)) _).
   destruct ready as (_ & _ & _ & Mk). exact (Seed y (Mk u (u/2) (le_n _) (le_n _))).
 - unfold lin3xz3_adic.floorR. lia.
Qed.

Theorem choose : prepared d r u m b Next.
Proof.
 destruct (Z_le_gt_dec (tollL P) y) as [Charge|Low].
 { set (v:=returnFields d r u).
   exists false,u,(slotRuns P v),(botFront FE v),(lin3v23_rowt.botFront4 F1 v).
   split;[discriminate|]. split;[left;repeat split|].
   apply (lin3xt0_krow.read_returned d r u m b Basic ltac:(lia) U);[|exact (fun _=>final_mark)].
   intros _. exact (conj ready (conj (clear_at _ (le_n _)) Charge)).
 }
 apply Z.gt_lt in Low. destruct (K Low) as [Higher L]. pose proof (free ltac:(lia) L) as Free. pose proof (lin3zg_free.f_base _ _ _ _ Free) as Bs.
 assert (Slot:exists cy S0 f f1,(cy=true -> Next /\ f<>FV /\ f1<>FV) /\
   lin3zg_deck.nearReads P S0 f f1 /\
   forall R X,lin3xy2_tape.advance cy (Pnx P) (lin3e570_ready.childClock d r h) R X ->
     lin3xy2_tape.turnsOn d r u R (S0 X)).
 { destruct (lin3zg_free.free_slot _ _ _ _ Free Low) as [(S0 & f & f1 & Vs & Rd)|Cr].
   - exists false,S0,f,f1. split;[discriminate|]. split;[exact Rd|].
     intros R X Ch. change (X=R) in Ch. subst X. exact (Vs R).
   - destruct (Send Higher Cr) as (Win & NextOK).
     pose proof (lin3xi2_spent.date40 _ (proj1 (proj2 Cr)) ltac:(lia)) as Ph.
     exists true,(trailRuns [lin3e768_pass.backGap P y (lin3e570_slots.feeAt d r (thirdDate h))]),FE,F1.
     split;[intros _;split;[exact NextOK|split;discriminate]|].
     split;[exact (lin3zg_free.carry_read _ _ _ Bs Low Cr)|].
     intros R X. exact (lin3xy4_gate.send_visit d r h u R X Bs Ph Low (proj2 (proj2 Cr)) Blocks Win). }
 destruct Slot as (cy & S0 & f & f1 & Pass & Rd & Vs).
 exists cy,(S u),S0,f,f1. split;[exact Pass|]. split.
 - right. exact (conj eq_refl (conj L (conj Low Vs))).
 - exact (lin3zg_deck.slot_read _ _ _ Bs Low S0 f f1 m b Rd L final_mark).
Qed.
End Row.
End lin3xy2_rows.

Module lin3xz1_pass.
(* A single traversal for the ordinary stacks and the line. At the
   tenth visit the starting dates, plus three, are 13 times a power
   of four. A row chooses its slot, asks for the upper stack with or
   without an extra turn and uses exactly that suffix in both walks. *)
Import lin3r_rules lin3b2_rle lin3e41_tow lin3e20_zone lin3e570_row lin3e570_ready lin3e565_seed lin3e565_tail
 lin3xy2_tape lin3i36_visit lin3xz1_state.
Local Notation FV := lin3f27_link.FV.
Local Notation deadline := lin3xy0_link.deadline.
Local Notation height := lin3xy0_link.height.
Local Notation atDate := lin3xy0_link.atDate.
Import lin3xw3_top.
Import lin3h53_stack.
Definition reads c b P gr n B := forall fr,(b=true -> fr<>FV) ->
 exists out,lin3xv4_link.stackRead P c b n gr fr out B.

(* The reader can charge either head and the possible extra turn. *)
Lemma charge d r u m c b : 9<=u -> u<=m ->
 height d r u m c b+thirdLength u*(Pnx (dP d)+4)<=m*(dP d+4).
Proof.
 intros U L. pose proof (third_tail u U) as Tail. unfold thirdDate in Tail.
 assert (V:u<=deadline m b<=S m) by (unfold lin3xy0_link.deadline;destruct b;lia).
 pose proof (lin3v06_grow.charged d r u _ m (thirdLength u) V ltac:(lia)) as Bound.
 unfold lin3xy0_link.height. destruct (b && negb c)%bool;lia.
Qed.
Import lin3e27_geo lin3e39_inst lin3e549_weight lin3e566_weight lin3e566_core lin3e573_order.
Local Notation valueAt := lin3e573_order.valueAt.
Section Accounts.
Variables (k L:nat) (q:Z) (ds:nat->ldat) (rs:nat->Z) (cut due:nat->nat).
Hypothesis KL : k=L+5.
Hypothesis Rows : forall i,i<=L -> facts k q i (ds i) (rs i) (cut i) (due i).
(* The two accounts are consecutive terms of massAt. The four-step
   identity therefore applies without reconstructing either clock. *)
Lemma adjacent i t : i<L -> 3<=t ->
 lin3exv_edge.linked k (S i) (rowPrice (ds i) (rs i) (4*t))
   (valueAt (ds (S i)) (rs (S i)) (t-3) 0).
Proof.
 intros I T.
 destruct (Rows i ltac:(lia)) as ((El & Ek & _) & _ & (_ & ((Dv & _ & Pos & _) & _) & _) & _ & _ & A & _).
 destruct (Rows (S i) I) as (_ & _ & _ & _ & _ & B & _).
 change (rowPrice (ds i) (rs i) (4*t)) with (valueAt (ds i) (rs i) (4*t) (4*t/2)).
 replace (4*t/2) with (2*t) by (apply (Nat.div_unique _ _ _ 0);lia).
 pose proof (A (4*t) (2*t) ltac:(lia)) as X.
 pose proof (B (t-3) 0 (Nat.le_0_l _)) as Y.
 unfold lin3exv_edge.linked. unfold vL in X,Y. split.
 - rewrite <-El,<-Ek.
   change (0<=capital (ds i) (valueAt (ds i) (rs i) (4*t) (2*t)))%Z.
   rewrite mass_mark by (assumption || lia).
   exact (Z.mul_nonneg_nonneg _ _ (lin3w11_rows.gain_nn _ _ _ (proj1 (proj2 Dv))) Pos).
 - rewrite X,Y. exact (lin3exv_rows.four_exact (lin3e38_lvl.PL k (S (S i))) (lamT (S i))
     (lin3w11_mass.massAt k q i) t (4*t) 3 T eq_refl).
Qed.
End Accounts.

Section Stack.
Import lin3e588_cost lin3xk4_tight lin3h68_root lin3e653_start.
Variables (o:bool) (k L root:nat).
Local Notation ds := (rD k).
Local Notation rs := (rowValue o k).
Local Notation cut := (stopAt k (seedFactor o) root).
Local Notation due := (dueAt k (seedFactor o) root).
Local Notation W := (dP (ds (S L))).
Local Notation guard i := (lin3f27_link.feeBound (ds i) (rs i) (due i)).
Local Notation AP := lin3e9_unit.AP.
Hypothesis KL : k=L+5.
Hypothesis Dates : lin3xw7_top.dated k cut.
Let Rows i (I:i<=L) := at_stop o k root i ltac:(lia) Dates.
Let paired := adjacent k L (rootPrice o k) ds rs cut due KL Rows.
Definition funded i :=
 (valueAt (ds i) (rs i) (due i-1) 0<=AP (dP (ds i)))%Z /\
 (cut i=due i -> (lin3e227_upper.tollL (dP (ds i))<=rowPrice (ds i) (rs i) (cut i))%Z).

Lemma first : limitL o k (4*root+11) -> cut 0<=root -> funded 0.
Proof.
 intros Limit Early. unfold funded. change (due 0) with (S root). split;[|lia]. replace (S root-1) with root by lia.
 destruct (Rows 0 (Nat.le_0_l _)) as (_ & _ & _ & _ & _ & A & _).
 exact (lin3exv_dates.cap_root o k root _ ltac:(lia) Limit (A root 0 (Nat.le_0_l _))).
Qed.

(* Both directions pay a complete block from the same prefix. *)
Lemma blocks i : i<=L -> forall j,j<=thirdLength (cut i) -> lin3e583_block.routePaid (ds i) (rs i) j.
Proof.
 intros I j J. destruct (Rows i I) as (_ & Date & _ & _ & _ & _ & _ & Prefix).
 pose proof (lin3xw7_clock.date_low _ _ _ Date).
 pose proof (third_tail (cut i) ltac:(lia)) as Ph. unfold thirdDate in Ph.
 apply (lin3ex6u_c_h50_bridge.rect_paid _ _ _ _ Prefix);lia.
Qed.

(* The two consecutive multiples of four bracket the stop. The
   upper one pays any tie, even if the parent sends no carry. *)
Lemma marks i : funded i -> i<L -> funded (S i) /\
 (lin3zg_free.carries (ds i) (rs i) (cut i) -> guard (S i)).
Proof.
 intros [_ Tie] I.
 destruct (Rows i ltac:(lia)) as ((_ & _ & Ep & Ec & _ & (_ & _ & _ & A & T & _) & _) & Date & (_ & ((V & _ & Pos & _) & _) & Fund) & Le & Stop & _).
 destruct (Rows (S i) I) as ((_ & _ & En & _ & _ & Ra & _) & Day & (_ & Pl & _) & _).
 set (d:=ds i) in *. set (r:=rs i) in *. set (u:=cut i) in *.
 pose proof (lin3xw7_clock.date_low _ _ _ Day) as F1.
 pose proof (lin3xw7_clock.date_low _ _ _ Date) as F.
 assert (H:due (S i)=thirdLength u) by reflexivity.
 pose proof (third_tail u ltac:(lia)) as Q. unfold thirdDate in Q.
 set (t:=thirdLength u+3).
 pose proof (paired i t I ltac:(unfold t;lia)) as B. fold d r in B.
 replace (t-3) with (due (S i)) in B by (unfold t;lia).
 split;[split|].
 - clear B t. set (t:=thirdLength u+2). replace (due (S i)-1) with (t-3) by (unfold t;lia).
   rewrite En. refine (Z.le_trans _ _ _ (lin3exv_edge.next_quarter k (S i) _ _ ltac:(lia)
     (paired i t I ltac:(unfold t;lia)) _) (lin3exv_dates.tops_ap k (S i) ltac:(lia))).
   pose proof (proj2 (lin3e570_block.price_bounds _ _ _ (Fund (4*t) ltac:(unfold t;lia)))) as P.
   rewrite Ec in P. unfold lin3e586_gain.ceiling in P. fold d r. lia.
 - intro E. rewrite E. apply (lin3xy2_rows.tie _ _ (due (S i)) ltac:(lia) Pl Ra).
   rewrite En. apply (lin3exv_edge.next_floor k (S i) _ _ ltac:(lia) B).
   pose proof (row_order d r u (4*t) V Pos ltac:(unfold t;lia)).
   rewrite Ec in Stop,A. unfold lin3e586_gain.ceiling in Stop,A.
   pose proof (lin3w11_rows.size_pow _ (lin3w11_rows.size_ge k i ltac:(lia))). lia.
 - intros (_ & M4 & Ch). fold u in M4. pose proof (Nat.div_mod u 4 ltac:(lia)).
   replace (4*t) with u in B by (unfold t;lia).
   refine (lin3exv_edge.extra_case k (S i) _ _ _ _ ltac:(lia) En B _).
   rewrite <-Ep. unfold lin3e772_index.chargeAt in Ch. fold d r u in Ch.
   pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (dP d)) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma kind i b : i<=L -> funded i -> (b=true -> guard i) ->
 prepared (ds i) (rs i) (cut i) (due i) b (i<L /\ guard (S i)).
Proof.
 intros I Funds Ask. destruct (Rows i I) as (Deck & Date & Basic & Bound & Stop & _ & Final & Prefix).
 refine (lin3xy2_rows.choose k i _ _ _ _ _ _ _ ltac:(lia) Deck Date Basic Bound Stop (proj1 Funds) Ask (blocks i I) _).
 - intro Low. destruct Funds as [_ Tie]. assert (Short:cut i<due i) by lia.
   assert (i+5<>k) by (intro E;pose proof (proj2 (Final E) Short);lia). lia.
 - intros J Cr. split.
   { apply (lin3ex6u_c_h50_bridge.rect_window _ _ _ _ Prefix).
     destruct (lin3e562_fields.odd_offsets (thirdDate (thirdLength (cut i)))) as (A & C & _).
     - symmetry. apply (Nat.mod_unique _ _ (4+2*thirdLength (cut i)));unfold thirdDate;lia.
     - lia. }
   split;[lia|exact (proj2 (marks i Funds ltac:(lia)) Cr)].
Qed.

(* Each row supplies two tapes. The first is present on return,
   the second is used only if the parent asks for one more walk. *)
Theorem stack c a : forall i b,i+a=S L ->
 (i<=L -> funded i) -> (b=true -> i<=L /\ guard i) ->
 let d:=ds i in let r:=rs i in let u:=cut i in let m:=due i in
 exists B gr,
  rowsPassM (dP d) (rowIn d r) (layersAt ds rs i a) W u m (B false) /\
  (forall T,advance b (dP d) (rowIn d r m) (B false T) (B b T)) /\
  gr+10*(W+4)<=m*(dP d+4) /\ reads c b (dP d) gr a (B b).
Proof.
 induction a as [|a IH];intros i b E Funds Ask d r u m.
 { rewrite Nat.add_0_r in E. subst i. assert (b=false) by (destruct b;[pose proof (Ask eq_refl);lia|reflexivity]).
   subst b. destruct (Rows L (le_n _)) as (_ & _ & _ & _ & _ & _ & Final & _).
   assert (M:m=10) by (change (thirdLength (cut L)=10);rewrite (proj1 (Final ltac:(lia)));reflexivity).
   pose proof (Dates (S L) ltac:(lia)) as H. replace (k-4-S L) with 0 in H by lia. fold u in H.
   rewrite M. exists (fun _ : bool=>fun X:list run=>X),0. split.
   - intros A R t s (Fl & _) S1. exists s. split;[constructor|]. split;[exact (Fl _ _ _ _ _ [] S1 eq_refl)|lia].
   - split;[intro;reflexivity|]. split;[exact (le_n _)|]. intros fr _. exists fr. exact (lin3xv4_state.stack_empty _ _ _ _). }
 assert (I:i<=L) by lia. specialize (Funds I).
 destruct (Rows i I) as (_ & Date & (Reg & _ & Fund) & D & _).
 pose proof (blocks i I) as Pay.
 assert (U:9<=cut i) by (pose proof (lin3xw7_clock.date_low _ _ _ Date);lia).
 destruct (kind i b I Funds (fun H=>proj2 (Ask H))) as (cy & v & S0 & f & f1 & Next & Birth & More & Read).
 fold d r u m in U,D,Reg,Pay,Fund,Birth,More,Read.
 assert (At:v<=m) by (destruct Birth as [(B & _)|(B & Um & _)];lia).
 destruct (IH (S i) cy ltac:(lia) (fun J=>proj1 (marks i Funds J)) (fun C=>proj1 (Next C)))
   as (X & gr & Forward & Extra & Price & Back).
 change (due (S i)) with (thirdLength u) in Forward,Extra,Price.
 change (dP (ds (S i))) with (Pnx (dP d)) in Price.
 exists (fun ask T=>atDate d r u v S0 (deadline m ask) (X cy T)),(height d r u m c b+gr).
 split.
 - intros A R w s V Below. pose proof (third_tail u U) as Ph.
   pose proof (over_visits A d r m (thirdLength u) Reg ltac:(lia) Pay V) as V2.
   destruct (Forward _ R w s V2 Below) as (mid & Run & O & _).
   destruct (arrive d r (thirdLength u) u m A _ [] mid ltac:(lia) ltac:(lia)
     (fun x J=>Fund x (proj2 J)) V O) as (z1 & s1 & Run1 & Start & Rt).
   destruct (resume d r u m cy v S0 A _ _ z1 s1 Birth At
     (fun j J=>More j ltac:(unfold lin3xy0_link.deadline;destruct b;lia)) V
     (Extra (runsZ W w R)) Start Rt) as (dst & Run2 & End & Go).
   pose proof (evstep_trans _ _ _ _ Run Run1) as Path.
   exists dst. split;[exact (evstep_trans _ _ _ _ Path Run2)|].
   split;[exact End|]. intro H. exact (evstep_progress_trans _ _ _ _ Path (Go H)).
 - split.
   + intro T. destruct b;[exact (More m ltac:(cbn [lin3xy0_link.deadline];lia) (X cy T))|reflexivity].
   + split.
     * pose proof (charge d r u m c b U D) as C. clear - Price C. lia.
     * intros fr Nf. set (f' :=lin3xy0_link.next (v=?m) f f1 b fr).
       assert (Door:cy=true -> f'<>FV).
       { intro C. destruct (Next C) as (_ & F & F1).
         unfold f',lin3xy0_link.next. destruct (v=?m),b,fr;assumption. }
       destruct (Back f' Door) as (out & Wk). exists out.
       pose proof (proj1 (proj1 Reg)).
       exact (lin3xv4_state.stack_cons (dP d) c b cy a _ _ _ fr f' out _ (X cy)
         ltac:(lia) (Read c fr Nf) Wk).
Qed.
End Stack.

Import lin3e221_loop lin3e223_place lin3e636_base lin3e549_bounds lin3e786_clock lin3e676_root.
Import lin3e588_cost lin3xk4_tight lin3h68_root lin3e653_start.
(* At every root the last call is followed by zero to three quiet
   visits. Use the same caller from the tenth visit until that cut. *)
Theorem through_root o n L C c b :
 let k:=level n in let m:=lin3e668_law.finalCall C in
 let D:=rD k in let R:=rowValue o k in
 let W:=dP (D (S L)) in
 k=L+5 -> firstOverL o k C ->
 (b=true -> lin3f27_link.feeBound (D 0) (R 0) (S m)) ->
 exists B gr,
  (forall T w x,layersAt D R 0 (S L) (callState o n) T 10 w x ->
    exists dst,x -[tm]->+ dst /\ arrivedO o n C (B false (runsZ W w T)) dst) /\
  (forall T,@lin3yc1_form.rowUse o k m b (B false T) (B b T)) /\
  gr+10*(W+4)<=S m*(Pnx (upperP k)+4) /\ reads c b (Pnx (upperP k)) gr (S L) (B b).
Proof.
 intros k m D R W E Over Ask.
 destruct (lin3xw7_top.calendar o k C ltac:(lia) Over) as (Dates & Open & Window).
 fold m in Window,Dates,Open. pose proof (proj1 Over) as Lim.
 pose proof (proj1 Over (4*m+11) ltac:(unfold callDate in Window;lia)) as Paid.
 destruct (stack o k L m E Dates c (S L) 0 b eq_refl
    (fun _=>first o k L m E Dates Paid Open) (fun H=>conj (Nat.le_0_l _) (Ask H)))
    as (B & gr & Forward & Extra & Price & Back).
 exists B,gr. split;[|exact (conj Extra (conj Price Back))].
 intros T w x Start.
 assert (Early:start (S L)<=m).
 { pose proof (Dates 0 ltac:(lia)) as F. replace (k-4-0) with (S L) in F by lia. unfold start. lia. }
 assert (On:layersAt D R 0 (S L) (endClock o n m C) T 10 w x).
 { refine (layers_change _ _ _ _ _ _ _ _ _ _ Start).
   intros Y t s At. unfold endClock. rewrite (proj2 (Nat.leb_le _ _) Early). exact At. }
 pose proof (end_visits o n C ltac:(lia) Lim (root_walk o n C ltac:(lia) Lim) m Window) as V.
 destruct (Forward _ T w x V On) as (dst & _ & End & Go).
 exists dst. split;[exact (Go (proj2 (Nat.lt_succ_r _ _) Open))|].
 unfold endClock in End. change (dueAt k (seedFactor o) m 0) with (S m) in End.
 rewrite (proj2 (Nat.leb_gt (S m) m) ltac:(lia)) in End. exact End.
Qed.
End lin3xz1_pass.
