(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require TM.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle d25_to_s5_absorb e108_to_xv8_fall e111_conv_to_int e121_to_e202_path e122_to_i44_rear
 e131_to_f79_base e134_to_i06_rear e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e206_to_e482_bill e206_to_e618_low e20_to_xh4_ser e210_to_e690_price
 e21_to_e196_balance e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e235_to_x75_room e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf
 e27_to_e38_up e306_to_e534_residue e311_to_e525_entry e318_to_i23_rows e326_to_e326_convert e331_to_e709_stage e33_to_e509_amount e35_to_e702_origin
 e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_w48_pow e407_to_e490_ten e415_to_e415_join e445_to_i49_final e450_end_to_trail e450_to_xw2_fold e478_to_e478_gen
 e488_to_e607_rise e494_to_h10_route e495_to_e498_short e556_to_i44_tape e573_to_e601_four e702_to_xd9_head e702_to_xu6_ser e708_to_v21_tight e724_to_xv5_poly
 e726_to_xu2_inst e74_to_e96_ind e768_to_ya5_kstop e83_to_e105_model e84_to_e734_frozen e89_to_e493_accept e89_to_e701_range e9_to_e16_pi ex4_to_xp0_read
 exi_to_xx3_fit exv_to_exv_law exv_to_zg_exit f01_to_xw2_walk f10_to_f10_stage f80_to_xv9_deep h90_to_h90_root h96_to_xt6_three i38_to_x03_budget r_to_t_count
 v06_to_x47_face xm9_to_xs8_wroute.
From L3 Require lin3yb1_mnum.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation APz := lin3e9_unit.AP.

Module lin3x07_four.
Import Znumtheory Zpow_facts lin3e35_kap lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Section Four.
Variable (n:nat).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation hh := (S (S (S (S kk)))).
Local Notation u4 := (lin3h94_tail.turnsLeftO true (S n) hh).
Definition qeLift : nat := PK ka+4+u4*(PK ka+3)+S (S dd).
End Four.
End lin3x07_four.

Module lin3xs8_lband.
(* A line shifts the first pair by three columns and one date.
   This changes its starting amount but leaves all stop prices intact. *)
Import lin3e83_law lin3e221_loop lin3e227_relay lin3e308_gate lin3e368_origin lin3e787_stop lin3h05_origin lin3h92_meter.
Local Open Scope nat_scope.
Local Opaque pK lastTurnL.
Section Line.
Variable n : nat.
Local Notation k := (level n).
Local Notation q := (lastTurnL k).
Local Notation j := (nextEight (indexO true q+8)).
Local Notation d := (twoExtra (S (S (countO true q)))).
Definition lineSpec := stopSpec k j d.
Lemma line_amount : amount k j d=measuredL k q.
Proof.
 replace j with (17+8*(q+2)) by (unfold nextEight,indexO;cbn [origin];lia).
 replace d with (2+2*(q+2)) by (unfold twoExtra,countO;cbn [origin];lia).
 exact (meter_formulaL k (q+2)).
Qed.
Lemma line_site : first_dateO true k<=q -> lineSpec (pick (2^pK k) (measuredL k q)).
Proof.
 intro FD. exact (price_spec k j d _ ltac:(unfold level;lia) (lin3v20_tail4.large_line true n q FD)
   line_amount (proj1 (Z.ltb_ge _ _) (proj1 (lin3i38_budget.turn_cutL k)))).
Qed.
End Line.
End lin3xs8_lband.

Module lin3x31_line.
(* The full exit and the front of an empty root. *)
Import Individual62.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Definition emptyFront (t0:nat) : lin3f27_link.front := if t0=?0 then FV else F1.
End lin3x31_line.

Module lin3xs8_band.
(* the MergeFour stop for crossing ratios from 75/11 to 160. *)
Import Individual62 lin3e223_place lin3e92_inv lin3e83_law lin3e308_gate lin3e308_test lin3e308_factor lin3e525_relay lin3e699_bound
 lin3e224_class lin3e699_guard lin3e699_pin lin3e93_sweep lin3xs8_full lin3xs8_cap.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition fullFour k q := lin3e787_stop.fullPrice true (2^pK k) (measured k q).
Theorem chooses_full k : (6<=k)%nat -> let q:=lastTurn k in
 fullFour k q -> mergeFull k (20+8*(q+2)) (3+2*(q+2)).
Proof.
 intros K q H. pose proof (proj1 (turn_spec k K)).
 exact (lin3v04_band.full_merge true k _ _ _ ltac:(lia) (current_range k (q+2) ltac:(lia))
   (meter_formula k (q+2)) H).
Qed.
End lin3xs8_band.

Module lin3ya7_exit.
(* A line reaches its last turn by any supported root. An immediate pass
   takes one last visit. A late pass always takes two. *)
Import Individual62 lin3xh4_ser lin3r_rules lin3b2_rle lin3e35_kap lin3e221_loop lin3e93_sweep lin3e223_place lin3h05_origin lin3e137_cnt lin3h15_e504_hist
 lin3h15_e525_plan lin3e41_tow lin3e20_zone.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation rearAfter := lin3e716_iter.rearAfter.
Local Notation wid n := (lin3e395_band.initial_width (S n)).
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation qeLift := lin3x07_four.qeLift.
Local Notation u4 n := (lin3h94_tail.turnsLeftO true (S n) (S (S (S (S (lin3h05_origin.pairsO true (lastTurnL (level n)))))))).
Definition readyAt := lin3x03_root.readyAt.
Definition refusedAt := lin3x03_root.refusedAt.
Definition savedAt (n CR h mm:nat) : nat := savedCount (d0 n) (r0 n) CR h (mm-CR).
Definition rearAt (n CR h mm:nat) (B:list run) : list run := rearAfter (d0 n) (r0 n) CR h (mm-CR) B.
(* The exit supplies a bound for the last price. This also covers a zero
   marker, in which case the first row accepts the unmodified residue. *)
Definition lineExit n L (fr:lin3f27_link.front) qe : Prop :=
 lin3f27_link.feeBound (d0 n) (r0 n) L /\ forall CR h B,readyAt n CR h -> 2*(8*level n+64)<=CR ->
 let count:=savedAt n CR h (S L) in
 lin3e725_tag.pricesFit (d0 n) (r0 n) (S L) count -> 64<=qe ->
 qe+1+count<=lin3e714_train.limit (upperP (level n)) ->
 forall c,refusedAt n CR h B c -> exists dst,c -[tm]->+ dst /\
  lin3i03_meter.metAt (wid n) (S n) (lin3i47_metfront.frontR 9 (upperP (level n)) fr (qe+count))
    (den (rearAt n CR h (S L) B)) dst.
Definition rootTape n CR h B i := lin3e766_roll.afterPasses (d0 n) (r0 n) CR h i B.
Section Stops.
Variable n : nat.
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation QL := (lastTurnL ka).
Hypothesis K : 5<=ka.
Lemma big_up : 128<=up.
Proof. pose proof (proj1 (lin3e707_token.large_scale ka ltac:(clear - K;lia))) as S1. revert S1. unfold upperP,Pnx,PK. generalize (P0K ka). clear. intros. lia. Qed.
Section Root.
Variables (CR h:nat) (B:list run).
Hypothesis RR : readyAt n CR h.
Lemma saved_next i : CR<=i -> savedAt n CR h (S i)=wideMarker (d0 n) (r0 n) i.
Proof. intro L. unfold savedAt. replace (S i-CR) with (S (i-CR)) by (clear - L;lia). cbn [lin3e716_iter.savedCount]. f_equal. clear - L. lia. Qed.
(* The last two line visits use the ordinary walk on the very same
   suffix, even if the first marker at the last date has been spent. *)
Lemma next_root i : CR<i ->
 lin3e672_lean.walks up (lin3h05_origin.atDateO true ka i) []
   (rootTape n CR h B i) [] (rootTape n CR h B (S i)).
Proof.
 intro L. destruct (lin3h70_root.bottom_readyL true ka K) as [V Rap].
 pose proof (lin3e771_walk.next_pass (d0 n) (r0 n) CR h i B V Rap
   (lin3e695_base.root_lined ka (PeanoNat.Nat.lt_le_incl _ _ K)) ltac:(lia) ltac:(lia) (proj1 (proj2 RR))) as Act.
 rewrite lin3h70_root.bottom_cashL in Act by (clear - K;lia).
 rewrite (@lin3h15_e525_plan.amount_at true) in Act. exact Act.
Qed.
Theorem shift_any (c:Q*tape) : refusedAt n CR h B c ->
 exists dst,c -[tm]->+ dst /\
  lin3i39_tail.beforeShiftO true n QL (den (rootTape n CR h B (S QL)) 0inf) dst.
Proof.
 intros [At _]. pose proof (proj2 (proj2 RR)) as Late.
 pose proof (Nat.lt_le_incl _ _ (Nat.le_lt_trans _ _ _ (proj1 RR) Late)) as FD.
 exact (lin3i39_tail.shift_first true n _ QL [] c _ [] FD At (next_root QL Late)).
Qed.
End Root.
Import lin3xt6_route lin3xt6_reg lin3xs4_stop lin3xu5_route lin3h94_tail lin3x03_tape.
Local Notation pairs := (pairsO true QL).
Local Notation short := (lin3x07_short.qeShort n).
(* Only the number of root visits changes. Read the meter and the
   saved gaps at the last date j on either path. *)
Lemma exit_at Ev One j fr qe (P:sst->Prop) :
 let RT:=route_even true n Ev One in
 lin3f27_link.feeBound (d0 n) (r0 n) j ->
 (forall CR h,readyAt n CR h -> 2*(8*ka+64)<=CR ->
   fr=lin3f27_link.FV -> 0<savedAt n CR h (S j)) ->
 (forall s,P s -> atWidth RT qe fr s) ->
 (forall CR h B mid,readyAt n CR h ->
   lin3i39_tail.beforeShiftO true n QL (den (rootTape n CR h B (S QL)) 0inf) mid ->
   reaches RT P (rootTape n CR h B (S j)) mid) ->
 lineExit n j (settle fr) qe.
Proof.
 intros RT Fee Pos Out Visit. split;[exact Fee|].
 intros CR h B RR Big count Pf Q0 Lm c H. unfold count in *.
 destruct (shift_any CR h B RR c H) as (mid & Run1 & Bs).
 destruct (meter_read RT _ _ _ _ _ mid (reg_fold n Ev One) Out (Visit CR h B mid RR Bs))
   as (mid2 & b & Run2 & C & En).
 destruct (met_entered_frontF (wid n) (S n) fr qe b (d0 n) (r0 n) (S j) (savedAt n CR h (S j))
   (rearAt n CR h (S j) B) mid2 eq_refl big_up Pf (fun E=>conj (C E) (Pos CR h RR Big E)) Q0 Lm En)
   as (dst & Run3 & At).
 exists dst. exact (conj (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run1 Run2) Run3) At).
Qed.
Hypothesis Irr : ka mod 4=1.
Theorem immediate :
 (lin3e573_order.valueAt (d0 n) (r0 n) QL 0<=lin3e9_unit.AP up)%Z ->
 (forall RT:Route true n,passAt RT QL) ->
 exists fr qe,fr<>lin3f27_link.FV /\ short<=qe<=S short /\ lineExit n QL fr qe.
Proof.
 intros Zero Pass. destruct (lin3v20_room.left_irr n Irr) as (Ev & One).
 pose proof (proj1 (lin3v20_room.line_room n QL (le_n _))) as Space.
 set (RT:=route_even true n Ev One).
 assert (W:widthAt RT QL=short).
 { pose proof (turns_gap true (S n) pairs (S (S pairs)) 2 ltac:(lia) ltac:(lia)) as U.
   unfold widthAt,oneW,lin3x07_short.qeShort. rewrite U. unfold tailSeedO. rewrite Ev,One.
   change (rt_w RT) with (PK ka+7). rewrite Nat.mul_add_distr_r. clear. lia. }
 destruct (Pass RT) as (fr & e & P & E & Out & Visit).
 exists (settle fr),(widthAt RT QL+e). split;[destruct fr;discriminate|]. split;[lia|].
 refine (exit_at Ev One QL fr _ P _ _ Out _).
 - exact (lin3xf5_scan.low_fee _ _ QL (proj2 (lin3h70_root.bottom_readyL true ka K)) Zero).
 - intros CR h RR Big _. pose proof (proj2 (proj2 RR)) as Lt. rewrite saved_next by lia.
   apply lin3i43_root.pos_wide;[clear - Big Lt;lia|exact Zero].
 - intros CR h B mid RR Bs. exact (Visit _ mid Bs).
Qed.
Theorem delayed :
 lin3e787_stop.fullPrice true (2^lin3e83_law.pK ka) (lin3h92_meter.measuredL ka QL) ->
 lin3f27_link.feeBound (d0 n) (r0 n) (S QL) ->
 exists fr,fr<>lin3f27_link.FV /\ lineExit n (S QL) fr (qeLift n).
Proof.
 intros Price Fee. destruct (lin3v20_room.left_irr n Irr) as (Ev & One).
 destruct (lin3v20_room.line_room n QL (le_n _)) as (Room & Fit).
 set (RT:=route_even true n Ev One).
 set (side:=lin3e709_walk.lastSide (rt_f RT) (u4 n)).
 set (t:=S (S (lin3e227_relay.twoExtra (S (S (countO true QL)))))).
 exists (settle (lin3i39_rows.entryFront side)). split;[destruct side;discriminate|].
 refine (exit_at Ev One _ _ _ (lin3xs8_wroute.wideP RT (u4 n) t) Fee _ _ _).
 - destruct side;discriminate.
 - replace (qeLift n) with (oneW RT (u4 n) t).
   + exact (wide_front RT _ _).
   + unfold oneW. change (rt_w RT) with (PK ka+7). unfold tailSeedO. rewrite Ev,One.
     unfold lin3x07_four.qeLift. fold t. clear. lia.
 - intros CR h B mid RR Bs. pose proof (proj2 (proj2 RR)) as Late.
   pose proof (Nat.lt_le_incl _ _ (Nat.le_lt_trans _ _ _ (proj1 RR) Late)) as FD.
   pose proof (lin3v04_band.full_merge true ka _ _ _ ltac:(clear;unfold level;lia)
     (lin3v20_tail4.large_line true n QL FD) (lin3xs8_lband.line_amount n) Price) as Bd.
   exact (full_pass true n RT QL _ _ mid FD Room Fit Bd Bs (next_root CR h B RR (S QL) ltac:(lia))).
Qed.
End Stops.
End lin3ya7_exit.

Module lin3ya4_miss1.
(* Both head digits read the same older word and paid train.
   The slot may consist of a marker alone, a train, or either followed
   by the older word. The same rule also reads a paid root's last slot. *)
Import Individual62 lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e105_skel lin3e111_marg lin3e525_tick lin3e714_reserve lin3e714_step lin3e714_train
 lin3e718_object lin3e93_sweep lin3f10_guard lin3f23_read lin3f27_link lin3h97_link lin3i03_meter lin3i42_link.
Local Opaque p4 BQ.
Import lin3e331_unit lin3e707_cost lin3f23_bottom lin3e729_slots lin3exi_bottom.
(* At a marker or train end only the front, residue and optional
   older word remain. This also handles a descent ending in KV. *)
Definition wordFront fr (b:option N) :=
 match b with None=>fr | Some _=>match fr with F1=>FV | _=>F1 end end.
Definition wordStep fr x P (b:option N) :=
 match b with None=>0 | Some _=>
   match fr with FE=>2*P+5+x | F1=>2*P+6+(1-x) | FV=>2*P+(3+x) end end.
Lemma word_after fr x mg P b r q s :
 x<=1 -> 128<=P -> rOK mg -> lin3xt2_read.wordAt P r b -> 65<=q -> q+1<=limit P ->
 margin mg (p4 (Pnx P)) (fK fr) (lin3xu3_core.digit fr x) q r s ->
 exists o l e,StepM s o l e /\ lin3xu3_core.at0 x mg (Pnx P) (wordFront fr b) (q+wordStep fr x P b) e /\
   forall T,den (runsB P b T) 0inf=o (den T 0inf).
Proof.
 intros X L R W Q U M. destruct b as [g|];cbn [lin3xt2_read.wordAt wordFront wordStep] in *.
 2:{ subst r. do 2 eexists. exists s. split;[exact (lin3xu3_core.nilX s)|]. rewrite Nat.add_0_r. split;[exact M|reflexivity]. }
 destruct W as (-> & Pb & Ch & Rb). destruct fr.
 - destruct (lin3v23_word.word_from_E x mg P g q s X R L Pb Ch Rb Q U M) as (e & V & F).
   do 2 eexists. exists e. split;[exact V|]. split;[rewrite !Nat.add_assoc;exact F|].
   intro T. rewrite frozen_rear. reflexivity.
 - destruct (lin3v23_word.lone_word mg P (1-x) q s g ltac:(lia) (proj1 R) L Ch ltac:(lia) U Pb Rb M) as (e & V & F).
   do 2 eexists. exists e. split;[exact V|]. split;[|intro T;rewrite frozen_rear;reflexivity].
   replace (1-(1-x)) with x in F by lia. replace (q+(2*P+6+(1-x))) with (q+(1-x)+(2*P+3)+3) by lia. exact F.
 - destruct (lin3e734_frozen.word_V mg mg P (Pnx P) x q s g X (proj1 R) (proj1 R) Ch
     (lin3e723_train.wider P q ltac:(lia) L ltac:(lia)) ltac:(lia) Pb ltac:(unfold Pnx;lia) M (fun _ H=>H))
     as (e & V & K). rewrite Rb in K.
   do 2 eexists. exists e. split;[exact V|]. split;[|intro T;rewrite frozen_view;reflexivity].
   replace (q+(2*P+(3+x))) with (q+x-1+(2*P+2)+2) by lia. exact K.
Qed.
Definition leadFront (side:bool) (a:option N) :=
 match a with Some _=>if side then FE else FV | None=>if side then F1 else FE end.
Definition afterSlot side (v:lin3e257_budget.fields) :=
 let '(_,_,a,b):=v in wordFront (leadFront side a) b.
Definition slotStep side x P (v:lin3e257_budget.fields) :=
 let '(_,_,a,b):=v in
 (match a with Some _=>P+4-offset side x | None=>1 end)+wordStep (leadFront side a) x P b.
Lemma slot_both side x mg P v f q s :
 x<=1 -> rOK mg -> rOK (mg+1) -> 128<=P -> botOKG P (FE,3) v -> botG (FE,3) v=(f,3) ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+10<=limit P -> entryB side x mg P q s ->
 exists o l e,StepM s o l e /\ lin3xu3_core.at0 x (mg+1) (Pnx P) (afterSlot side v) (q+slotStep side x P v) e /\
   forall T,den (slotRuns P v T) 0inf=o (den T 0inf).
Proof.
 intros X R R1 L Bg Fr Q U En. destruct v as [[[n G] a] b].
 pose proof (eq_refl:Pnx P=4*P+8) as Nx. pose proof (fun j=>small_cost P j L) as Co.
 pose proof (lin3x11_debris.p4_mono P (Pnx P) ltac:(lia)) as Mono.
 assert (W:match a with
   | Some y=>G=sixGap P /\ feeRange P y /\ lin3xt2_read.wordAt P (rN y) b
   | None=>feeRange P G /\ lin3xt2_read.wordAt P (rN G) b end).
 { destruct a,b;cbn [botOKG botG lin3xt2_read.wordAt] in *;unfold feeRange.
   - destruct Bg as (_ & E & ((A & B) & D) & T). refine (conj E (conj _ (conj D T))). lia.
   - destruct Bg as (_ & _ & E & V). injection Fr as _ D. exact (conj E (conj V D)).
   - destruct Bg as (_ & _ & ((A & B) & D) & T). refine (conj _ (conj D T)). lia.
   - destruct Bg as (((A & B) & D) & _). split;[lia|exact D]. }
 destruct a as [y|];cbn [afterSlot slotStep leadFront slotRuns] in *.
 - destruct W as (-> & Price & Last).
   assert (Fit:feeRange P (sixGap P)).
   { unfold feeRange. rewrite lin3xe3_bottom.six_val. pose proof (lin3e35_hcr.pow4_L P) as H.
     rewrite <-p4_eq,p4S' in H. lia. }
   destruct (lead_read side x mg P (p4 P) (sixGap P) [] P y q s X R L (Z.le_refl _) Co
     (Forall_cons _ Fit (Forall_nil _)) (fun _=>lin3e111_int.six_res P) ltac:(lia) Price Q ltac:(cbn [length];lia) En) as (d & O & M).
   set (j:=q+(P+4-offset side x)). replace (q+(length [sixGap P]+P+3-offset side x)) with j in M by (unfold j;cbn [length];lia).
   destruct (word_after (if side then FE else FV) x (mg+1) P b _ j d X L R1 Last ltac:(unfold j;lia)
     ltac:(unfold j;lia) ltac:(destruct side;exact M)) as (o & l & e & Run & End & D).
   do 2 eexists. exists e. split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) Run)|].
   split;[rewrite Nat.add_assoc;exact End|]. intro T. rewrite (view_unit [sixGap P] P y _ ltac:(lia)),D. reflexivity.
 - destruct W as (Price & Last).
   destruct (lin3xx3_fit.gap_step side x mg P G _ q s R L eq_refl Price Q ltac:(lia) En)
     as (o1 & l1 & d & O & M & V).
   destruct (word_after (if side then F1 else FE) x (mg+1) P b _ (q+1) d X L R1 Last ltac:(lia) ltac:(lia)
     ltac:(destruct side;exact M)) as (o & l & e & Run & End & D).
   do 2 eexists. exists e. split;[exact (StepM_trans _ _ _ _ _ _ _ O Run)|].
   split;[rewrite Nat.add_assoc;exact End|]. intro T. cbn [runsA]. rewrite V,D. reflexivity.
Qed.
Definition slotG x P (v:lin3e257_budget.fields) : nat := let '(_,_,a,b):=v in match a,b with None,None => 1 | Some _,None => P+4 | None,Some _ => 2*P+6+x | Some _,Some _ => 3*P+7+x end.
Theorem slot_near x mg P v f : x<=1 -> rOK mg -> rOK (mg+1) -> 128<=P -> botOKG P (FE,3) v -> botG (FE,3) v=(f,3) ->
 forall y s,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+3*P+10<=limit P -> lin3xu3_core.frontX x mg P y s ->
 exists o l e,StepM s o l e /\ margin (mg+1) (p4 (Pnx P)) (fK f) (lin3xu3_core.digit f x) (y+slotG x P v) 3 e /\ forall X,den (slotRuns P v X) 0inf=o (den X 0inf).
Proof.
 intros X R R1 L B F y s Y U En. destruct (slot_both false x mg P v f y s X R R1 L B F Y U En) as (o & l & e & V & M & D).
 assert (E:afterSlot false v=f) by (destruct v as [[[n G] [a|]] [b|]];injection F;auto).
 assert (A:slotStep false x P v=slotG x P v) by (destruct v as [[[n G] [a|]] [b|]];cbn [slotStep leadFront offset wordStep slotG];lia).
 rewrite E,A in M. exists o,l,e. exact (conj V (conj M D)).
Qed.
Lemma slotG_le x P v : 1<=slotG x P v<=3*P+7+x.
Proof. destruct v as [[[m G] [?|]] [?|]];unfold slotG;lia. Qed.
Lemma slotG_ge x P v f : botG (FE,3) v=(f,3) -> f<>FE -> P+4<=slotG x P v.
Proof. destruct v as [[[m G] [?|]] [?|]];unfold slotG;try lia. intros E N. injection E as <-. contradiction. Qed.
Theorem paid_near x mg P v g f : x<=1 -> rOK mg -> rOK (mg+1) -> 128<=P -> botOKG P (FE,3) v -> botG (FE,3) v=(f,3) -> (forall y,y<=limit P -> lin3e717_paid.endBounds P y g) ->
 forall y s,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX x mg P y s ->
 exists o l e,StepM s o l e /\ margin (mg+1) (p4 (Pnx P)) (fK f) (lin3xu3_core.digit f x) (y+(P+3+slotG x P v)) 3 e /\ forall X,den (lin3x47_face.paidBase P g v X) 0inf=o (den X 0inf).
Proof.
 intros X01 R0 R1 L Bg Fr EB y s Y Lim En. pose proof (eq_refl:Pnx P=4*P+8) as Nx. destruct (EB (y+P+1) ltac:(lia)) as ([A B] & Rs).
 destruct (lin3f23_read.six_arrive mg P x y s R0 ltac:(lia) ltac:(lia) ltac:(lia) En) as (a & E & F).
 destruct (bank_end mg (p4 P) KE x (y+P+1) a g KV x (3+(y+P+1)) (proj1 R0) (small_cost P (y+P+1) ltac:(lia) ltac:(change (y+P+1<=limit P);lia)) (big_price P ltac:(lia)) ltac:(lia) ltac:(discriminate) F A B eq_refl) as (u & V & M). rewrite Rs in M.
 assert (O:vobj s (OA (sixGap P::dtsN P) g)=Some u) by (cbn [vobj];rewrite E;exact V).
 destruct (slot_near x mg P v f X01 R0 R1 L Bg Fr (y+P+3) u ltac:(lia) ltac:(lia)) as (o & l & e & S2 & M2 & D2).
 { right. replace (S (y+P+3)) with (3+(y+P+1)) by lia. exact M. }
 do 2 eexists. exists e. split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) S2)|]. split;[replace (y+(P+3+slotG x P v)) with (y+P+3+slotG x P v) by lia;exact M2|].
 intro T. unfold lin3x47_face.paidBase. rewrite (view_unit [sixGap P] P g _ ltac:(lia)). rewrite D2. reflexivity.
Qed.
End lin3ya4_miss1.

Module lin3h99_price.
Import Znumtheory Zpow_facts lin3e27_geo lin3e38_k2 lin3e38_fin lin3e35_kap lin3e223_place lin3h15_e504_hist lin3e20_zone lin3e42_fast
 lin3h15_e505_pay lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Section Mass.
Context {LINE_ : lin3h15_base.Line}.
Lemma early_gen (k v:nat) :
 5<=k -> 2<=v -> @lin3h17_e546_gate.rootLimit LINE_ k v ->
 lin3e722_price.earlyPrice (upperP k)
   (lin3e257_gate.outR (lin3e257_measured.lowD k 3) (@due LINE_ k v) (lin3e259_index.markerAt 2 v)).
Proof.
 intros K L U. set (m:=lin3e259_index.markerAt 2 v).
 assert (J:m<v) by (unfold m,lin3e259_index.markerAt;pose proof (Nat.Div0.mul_div_le (v+1) 2);lia).
 pose proof (lin3e735_plain.plain_root LINE_ k ltac:(lia)) as Pl.
 change (lin3e722_price.earlyPrice (upperP k) (@exitPay LINE_ k v m)).
 rewrite <-(@mark_out LINE_ k v m ltac:(lia)),<-(lin3h70_root.bottom_priceL LINE_ k v m K).
 split;[|split;[|exact (lin3e725_tag.plain_digit _ _ v m Pl J)]].
 - pose proof (lin3e669_align.floor_value _ _ v m (proj1 Pl) ltac:(lia)) as H.
   change (lo2K k<=lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@due LINE_ k 0) v m)%Z in H.
   unfold lo2K in H. lia.
 - pose proof (proj1 (lin3h70_root.limit_marker LINE_ k v ltac:(lia)) U) as H. fold m in H.
   change (lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@due LINE_ k 0) v m<=M2K k)%Z in H.
   unfold M2K in H. unfold upperP. lia.
Qed.
Lemma back_token (P:nat) (t:Z) : lin3e724_tok.richToken P (t-2) -> lin3e724_tok.richToken P (Z.of_N (Z.to_N t-2)).
Proof.
 intro H. destruct H as ((A & B) & C).
 assert (E:Z.of_N (Z.to_N t-2)=(t-2)%Z) by lia. rewrite E. exact (conj (conj A B) C).
Qed.
Lemma price_at k v : 5<=k ->
 @lin3yb1_mnum.lx LINE_ k v=@exitPay LINE_ k v (lin3e259_index.markerAt 2 v).
Proof.
 intro K. unfold lin3yb1_mnum.lx. rewrite lin3h70_root.bottom_priceL by lia.
 exact (@mark_out LINE_ k v _ ltac:(lia)).
Qed.
Lemma early_price k v : 5<=k -> 2<=v -> @rootLimit LINE_ k v ->
 lin3e722_price.earlyPrice (upperP k) (@lin3yb1_mnum.lx LINE_ k v).
Proof. intro K. rewrite price_at by exact K. exact (early_gen k v K). Qed.
End Mass.
End lin3h99_price.

Module lin3i43_rslot.
Import lin3e35_kap lin3e221_loop lin3e223_place lin3e20_zone lin3e42_fast lin3e288_reserve lin3e259_index lin3e525_tick
 lin3h15_e505_pay lin3h17_e546_gate lin3x03_quiet lin3h99_price.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Definition slotFront (t:nat) := match t with 0=>FE | 1=>FV | _=>F1 end.
Lemma reg_rootG k : 5<=k -> RegA (upperP k).
Proof. intro K. exact (regA_PL k 1 ltac:(lia)). Qed.
Lemma four_rootG k : upperP k mod 4=0.
Proof. replace (upperP k) with ((PK k+2)*4) by (unfold upperP,Pnx;lia). apply Nat.Div0.mod_mul. Qed.
Section Mass.
Context {LINE_ : lin3h15_base.Line}.
Local Notation lx := (@lin3yb1_mnum.lx LINE_).
Local Notation prior := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation refund k m := (@lin3h17_e512_turn.refund LINE_ k (2*m+4)).
(* Three prices pay for the incoming refund. The next three are used
   only as the quiet visits place, merge, and place again. *)
Lemma root_refund k m : 5<=k -> @rootLimit LINE_ k (4*m+11) ->
 lin3e724_tok.richToken (upperP k) (Z.of_N (refund k m)).
Proof.
 intros K L. set (d:=2*m+4).
 assert (H:forall v j,2<=v -> v<=4*m+11 -> j=markerAt 2 v ->
   lin3e722_price.earlyPrice (upperP k) (@exitPay LINE_ k v j)).
 { intros v j V U ->. exact (early_gen k v K V (prior k v _ ltac:(lia) U L)). }
 apply back_token. refine (lin3e724_tok.returned_band _ _ _ _ (reg_rootG k K) (four_rootG k)
   (H (2*d+1) (S d) ltac:(unfold d;lia) ltac:(unfold d;lia) _)
   (H (2*d+2) (S d) ltac:(lia) ltac:(unfold d;lia) _)
   (H (2*d+3) (S (S d)) ltac:(lia) ltac:(unfold d;lia) _)).
 all: unfold markerAt; rewrite Nat.sub_diag,Nat.add_0_l.
 - apply (Nat.div_unique _ 2 _ 0);lia.
 - apply (Nat.div_unique _ 2 _ 1);lia.
 - apply (Nat.div_unique _ 2 _ 0);lia.
Qed.
(* Expose each actual row once, with its price at the marker of that
   turn. The reader and the walk now use the very same row equations. *)
Lemma cut_shapes n m :
 let k:=level n in let P:=upperP k in let G:=refund k m in
 let a:=lx k (4*m+12) in let b:=lx k (4*m+13) in let c:=lx k (4*m+14) in
 5<=k ->
 cutRow n m 0=(markerAt 2 (4*m+12),G,None,None) /\
 cutRow n m 1=(markerAt 2 (4*m+13),sixGap P,Some (hold P G a),None) /\
 cutRow n m 2=(markerAt 2 (4*m+14),lin3e735_fee.middleFee P b,None,Some (save P G a b)) /\
 cutRow n m 3=(markerAt 2 (4*m+15),sixGap P,Some (lin3e271_full.train_cost P b c),Some (save P G a b)).
Proof.
 cbv zeta. intro K. rewrite !price_at by exact K.
 set (d:=2*m+4+2).
 assert (M:markerAt 2 (4*m+12)=d /\ markerAt 2 (4*m+13)=S d /\
           markerAt 2 (4*m+14)=S d /\ markerAt 2 (4*m+15)=S (S d)).
 { unfold markerAt,d. repeat split; rewrite Nat.sub_diag,Nat.add_0_l; symmetry;
     [apply (Nat.div_unique _ 2 _ 1)|apply (Nat.div_unique _ 2 _ 0)|
      apply (Nat.div_unique _ 2 _ 1)|apply (Nat.div_unique _ 2 _ 0)];lia. }
 destruct M as (M0 & M1 & M2 & M3). rewrite M0,M1,M2,M3.
 replace (4*m+12) with (2*d) by (unfold d;lia).
 replace (4*m+13) with (S (2*d)) by (unfold d;lia).
 replace (4*m+14) with (S (S (2*d))) by (unfold d;lia).
 repeat split;reflexivity.
Qed.
Theorem root_slot n m t :
 let k:=level n in let v:=cutRow n m t in
 5<=k -> t<=3 -> @rootLimit LINE_ k (4*m+11+t) ->
 lin3i42_link.botOKG (upperP k) (FE,3) v /\ lin3i42_link.botG (FE,3) v=(slotFront t,3).
Proof.
 intros k v K T L. unfold v.
 destruct (cut_shapes n m K) as (Z & O & W & A).
 pose proof (reg_rootG k K) as R. pose proof (four_rootG k) as D.
 assert (Lim:forall Q,Q<=4*m+11+t -> @rootLimit LINE_ k Q).
 { intros Q H. exact (prior k Q _ ltac:(lia) H L). }
 pose proof (root_refund k m K (Lim (4*m+11) ltac:(lia))) as G.
 pose proof (lin3i20_kinds.rich_tagged _ _ G) as Tg. rewrite N2Z.id in Tg.
 destruct t as [|t].
 { rewrite Z. exact (conj (conj Tg I) eq_refl). }
 pose proof (early_price k (4*m+12) K ltac:(lia) (Lim (4*m+12) ltac:(lia))) as Pa.
 destruct t as [|t].
 { rewrite O. exact (lin3f54_fee.held_slot _ _ _ _ (proj1 R) Tg (proj1 Pa) (proj1 (proj2 Pa))). }
 pose proof (early_price k (4*m+13) K ltac:(lia) (Lim (4*m+13) ltac:(lia))) as Pb.
 pose proof (lin3xv5_poly.gap_of_token _ _ G) as Tk.
 destruct t as [|t].
 { rewrite W. split;[|reflexivity]. destruct Pb as (B & U & M).
   refine (lin3xv5_poly.word_slot _ _ _ _ _ R D Pa _ M Tk). lia. }
 assert (t=0) by lia. subst t. rewrite A. split;[|reflexivity].
 pose proof (early_price k (4*m+14) K ltac:(lia) (Lim (4*m+14) ltac:(lia))) as Pc.
 exact (lin3xv5_poly.pair_slot _ _ _ _ _ _ R D Pa Pb Pc Tk).
Qed.
End Mass.
End lin3i43_rslot.

Module lin3x31_guard.
Import Znumtheory Zpow_facts lin3e27_merge lin3e35_kap lin3e9_unit lin3e221_loop lin3e93_sweep lin3e223_place lin3e512_turn lin3h15_e504_hist lin3e41_tow
 lin3e20_zone lin3e42_fast lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation markerAt := lin3e259_index.markerAt.
(* The two even phases can both leave a held fee. With no word it
   consumes the refund, and with a word it consumes the middle fee. *)
Theorem empty_slot b n m t C :
 let k:=level n in let v:=@lin3x03_quiet.cutRow b n m t in let w:=lin3v15_empty.heldRow b k C v in
 5<=k -> C=4*m+12+t -> t<=3 -> lin3h68_root.firstOverL b k C -> lin3h68_root.rootEmptyL b k C ->
 (exists G a,v=(markerAt 2 C,G,None,a)) /\
 lin3i42_link.botOKG (upperP k) (FE,3) w /\ lin3i42_link.botG (FE,3) w=(lin3x31_line.emptyFront t,3).
Proof.
 intros k v w K Ec T F [Ev X]. unfold w,v.
 assert (Ph:t=0 \/ t=2) by (pose proof (Nat.div_mod_eq C 2);lia).
 pose proof (lin3i43_rslot.reg_rootG k K) as R.
 assert (Big:128<=upperP k) by (pose proof (proj1 (proj1 R));lia).
 assert (Y:(0<=@lin3yb1_mnum.lx b k C<=APz (upperP k))%Z).
 { split;[|exact X]. pose proof (proj1 (lin3h70_root.bottom_readyL b k K)) as V.
   pose proof (lin3e669_align.floor_value _ _ C _ V (lin3e669_align.marker_bound C)) as Lo.
   change (lin3e38_fin.lo2K k<=@lin3yb1_mnum.lx b k C)%Z in Lo. unfold lin3e38_fin.lo2K in Lo. lia. }
 pose proof (proj1 (@lin3i43_rslot.root_slot b n m t K T (proj1 F (4*m+11+t) ltac:(lia)))) as Sl.
 destruct (@lin3i43_rslot.cut_shapes b n m K) as (Z & _ & W & _).
 destruct Ph as [->| ->].
 - rewrite Z in Sl |- *. split;[replace C with (4*m+12) by lia;do 2 eexists;reflexivity|].
   exact (lin3v18_slot.fee_hold _ (markerAt 2 (4*m+12)) _ _ R Big (proj1 Sl) Y).
 - rewrite W in Sl |- *. split;[replace C with (4*m+14) by lia;do 2 eexists;reflexivity|].
   destruct Sl as (_ & _ & Ga & Pb & _ & Rb).
   pose proof (proj1 (@lin3h99_price.early_price b k (4*m+13) K ltac:(lia) (proj1 F (4*m+13) ltac:(lia)))) as Pos.
   exact (lin3v18_slot.pair_hold _ (markerAt 2 (4*m+14)) _ _ _ R Big Ga (lin3v18_slot.own_big _ _ R Pos) Y Pb Rb).
Qed.
End lin3x31_guard.

Module lin3xx3_read.
(* a unit marker is above any floor 4^f (lin3xx3_fit.floorOK).  Both entry paths read the same two trains. *)
Import Individual62 lin3e20_zone lin3e35_hcr lin3e105_skel lin3e525_tick lin3e714_train lin3e93_sweep.
Local Notation fitF := lin3xx3_fit.fitF.
Lemma six_fit P f j : lin3xx3_fit.floorOK P f -> S f<=S j -> j<=P -> fitF P f (sixGap j).
Proof.
 intros (L & Fl1 & Fl2 & _) Lo Hi. unfold lin3xx3_fit.fitF. rewrite lin3xe3_bottom.six_val. pose proof (pow4_L j) as E. rewrite <-p4_eq,p4S' in E.
 pose proof (lin3x11_debris.p4_mono f j ltac:(lia)) as A. pose proof (lin3x11_debris.p4_mono j (Pnx P) ltac:(unfold Pnx;lia)) as B.
 pose proof (big_price f ltac:(lia)) as C. clear - A B C E;lia.
Qed.
(* At KE the whole train remains. At KV the first six restores KE
   without advancing the size. In either case the rest has one price. *)
Import lin3e17_val lin3e51_sweepv lin3e714_reserve lin3e714_step lin3f10_guard lin3f27_link.
Local Opaque p4.
Definition remaining (side:bool) n := if side then n else n-1.
Theorem payment (side:bool) P f x n (g:N) mg q s :
 lin3xx3_fit.floorOK P f -> f+1<=n<=P -> fitF P f g -> rOK mg ->
 64<=q -> q+n<=limit P ->
 margin mg (p4 (Pnx P)) (lin3exi_bottom.exitK side) x q 2 s ->
 exists e,vobj s (OA (dtsN n) g)=Some e /\
  margin mg (p4 (Pnx P)) KV x (q+remaining side n+3) (rN g) e.
Proof.
 intros Fo N G O Q U H. pose proof Fo as (Big & F & _).
 set (C:=Pnx P) in *. assert (PC:P<=C) by (unfold C,Pnx;lia).
 assert (R:(1<=mg)%Z) by (unfold rOK in O;lia).
 pose proof (big_price C ltac:(lia)) as B.
 pose proof (limit_mono P C PC) as LC.
 assert (Train:exists a,vtrain s (dtsN n)=Some a /\
   margin mg (p4 C) KE x (q+remaining side n) 2 a).
 { destruct side.
   - exact (scale_six mg C KE x n R ltac:(lia) ltac:(discriminate) ltac:(lia) q s Q ltac:(lia) H).
   - pose proof (six_fit P f (n-1) Fo ltac:(lia) ltac:(lia)) as Fit.
     pose proof (lin3xx3_fit.cost_f P f q Fo ltac:(lia)). unfold lin3xx3_fit.fitF in Fit. fold C in Fit.
     destruct (turn_any mg (p4 C) x q 2 s (sixGap (n-1)) R B ltac:(lia) (or_introl Q) (or_introl eq_refl) H
       ltac:(lia) ltac:(lia)) as (u & V & M).
     unfold sixGap in M,V. rewrite lin3e111_int.six_res in M.
     destruct (scale_six mg C KE x (n-1) R ltac:(lia) ltac:(discriminate) ltac:(lia) q u Q ltac:(lia) M)
       as (a & E & A).
     exists a. split;[|exact A]. replace n with (S (n-1)) at 1 by lia.
     cbn [dtsN vtrain]. rewrite V. exact E. }
 destruct Train as (a & E & A). set (p:=q+remaining side n) in *.
 assert (PL:p<=limit P) by (unfold p,remaining;destruct side;lia).
 pose proof (lin3xx3_fit.cost_f P f p Fo PL). unfold lin3xx3_fit.fitF in G. fold C in G.
 destruct (end_any mg (p4 C) KE x p a true g (KV,x,3+p,rN g) R B
   ltac:(unfold p;lia) ltac:(discriminate) A ltac:(lia) eq_refl) as (e & V & M).
 exists e. split;[unfold vobj;rewrite E;exact V|rewrite (Nat.add_comm p);exact M].
Qed.
Import lin3b2_rle lin3e718_object lin3i03_meter.
(* The first train is x pairs shorter on the F1 path, but the second
   adds one more pair there. The total displacement is therefore 1-x. *)
Theorem two_trains (side:bool) x P f K n (g0:N) gs (r0 fee:N) mg q s :
 x<=1 -> lin3xx3_fit.floorOK P f ->
 Forall (fitF P f) (g0::gs) -> (forall b,lin3exi_bottom.endRes b (g0::gs)=2) ->
 1<=K<=2*P -> f+1<=n<=P -> length (g0::gs)+K+n=2*P+2 ->
 fitF P f r0 -> rN r0=2 -> fitF P f fee -> rOK mg -> rOK (mg+1) ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P ->
 lin3xx3_fit.entryB side x mg P q s ->
 exists o l e,StepM s o l e /\
  margin (mg+1) (p4 (Pnx P)) KV x (q+2*P+7+(if side then 1-x else 0)) (rN fee) e /\
  forall T,den (trailRuns (g0::gs) (runsA K (Some r0) (runsA n (Some fee) T))) 0inf=o (den T 0inf).
Proof.
 intros X Fo Fit Last Kb Nb Sum Rf Rr Fe O0 O1 Q Lim H. pose proof Fo as (Big & F & _).
 destruct (lin3exi_bottom.lead_read side x mg P (p4 f) g0 gs K r0 q s X O0 ltac:(lia)
   (lin3xx3_fit.floor_le _ _ Fo) (fun y=>lin3xx3_fit.cost_f _ _ y Fo) Fit Last ltac:(lia) Rf Q
   ltac:(lia) H) as (a & V & M). rewrite Rr in M.
 set (p:=q+(length (g0::gs)+K+3-lin3exi_bottom.offset side x)) in *.
 destruct (payment side P f x n fee (mg+1) p a Fo Nb Fe O1
    ltac:(unfold p,Pnx in *;lia) ltac:(unfold p;lia) M) as (e & W & A).
 do 2 eexists. exists e. split.
 - exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ V) (fullM_motion _ _ _ _ W)).
 - split.
   + replace (q+2*P+7+(if side then 1-x else 0)) with (p+remaining side n+3)
       by (unfold p,remaining,lin3exi_bottom.offset;destruct side;lia). exact A.
   + intro T. rewrite (view_unit (g0::gs) K r0 _ ltac:(lia)).
     change (runsA n (Some fee) T) with (trailRuns [] (runsA n (Some fee) T)).
     rewrite (view_unit [] n fee _ ltac:(lia)). reflexivity.
Qed.
End lin3xx3_read.

Module lin3xv4_read.
(* A missed visit consumes four times the deficit plus twelve.
   The rest retains the residue of the original gap. After reading
   the optional payment, an older word uses the same final step
   as in a whole train. *)
Import Individual62 lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e105_skel lin3e111_marg lin3e227_upper lin3e525_tick lin3e707_cost lin3e714_reserve
 lin3e714_step lin3e714_train lin3e718_object lin3e93_sweep lin3f10_guard lin3f27_link lin3i03_meter.
Local Opaque p4 BQ.
Lemma rest_res P x G v : (0<=v)%Z -> (v<=Z.of_N G-4*(tollL P-x)-12)%Z -> rN (Z.to_N (Z.of_N G-4*(tollL P-x)-12))=rN G.
Proof.
 intros V0 V. unfold rN. apply Nat2Z.inj. rewrite !N_nat_Z,!N2Z.inj_mod,Z2N.id by lia. change (Z.of_N 4) with 4%Z.
 replace (Z.of_N G-4*(tollL P-x)-12)%Z with (Z.of_N G+(-(tollL P-x)-3)*4)%Z by ring. apply Z_mod_plus_full.
Qed.
Definition slotRead P (G:N) (a b:option N) : Prop := match a with
 | None => lin3xt2_read.wordAt P (rN G) b
 | Some y => rN G=2 /\ (p4 P<=Z.of_N y<=64*p4 (Pnx P))%Z /\ lin3xt2_read.wordAt P (rN y) b end.
Definition frontL (b:option N) : front := match b with None => FV | Some _ => F1 end.

Definition front1 (a b:option N) : front := match a,b with None,None => FE | Some _,None => FV | _,_ => F1 end.
End lin3xv4_read.
