(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle e122_to_i44_rear e137_to_e293_walk e221_to_e308_gate e227_to_e373_lift e237_to_xx0_contact
 e235_to_x75_room e270_to_e615_leaf e318_to_i23_rows e331_to_e709_stage e38_to_e239_charge e39_to_w48_pow e415_to_e415_join e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen e494_to_h10_route
 e495_to_e498_short e556_to_i44_tape e573_to_e601_four e623_to_w03_size e726_to_xu2_inst e768_to_ya5_kstop e83_to_e105_model e89_to_e701_range e9_to_e16_pi ex4_to_xp0_read
 exv_to_exv_law exv_to_zg_exit f01_to_xw2_walk f10_to_f10_stage h90_to_h90_root h95_to_xx3_read i38_to_x03_budget v06_to_x47_face.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation FV := lin3f27_link.FV.
Local Notation FE := lin3f27_link.FE.

Module lin3xw5_facts.
(* Numbers of the line's last turn, for every level 1 mod 4 from 9 up. A = 2^pK k, Q = lastTurnL k, y = measuredL k Q, w = 266864896 y (= 1021*256*1021
   y).
   date_line : first_dateO true k <= Q.
   kept_at_last : marker 0 of a root row is at most AP at date Q.
   fee_next : it is at most 64 p4 above the toll at date Q+1 when 5 w <= A. *)
Import lin3e83_law lin3e221_loop lin3h92_meter lin3i38_budget.
Local Open Scope Z_scope.
Local Notation Q k := (lastTurnL k).
Local Notation Y k := (measuredL k (lastTurnL k)).
Local Notation upk k := (lin3e223_place.upperP k).
(* price of marker 0 of a root row at a date, on the line *)
Definition mark0 (k u:nat) : Z := lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0%nat) u 0.
Local Opaque Yq pK lin3e35_kap.P0K lastTurnL lin3e699_guard.lastTurn.
(* the last turn is late: Q > 2(8k+64) *)
Lemma turn_late k : (8<=k)%nat -> (2*(8*k+64)<Q k)%nat.
Proof.
 intro K. pose proof (lin3v06_dates.root_big k ltac:(lia)) as B.
 pose proof (lin3e699_bound.root_before_stop k ltac:(lia)). pose proof (turn_window k). lia.
Qed.
Theorem date_line k : (8<=k)%nat -> (lin3h05_origin.first_dateO true k<=Q k)%nat.
Proof. intro K. pose proof (turn_late k K) as L. apply lin3h05_origin.correct_dateO. cbn [lin3e368_origin.origin]. lia. Qed.
Lemma kept_before k q : (5<=k)%nat -> turnsOKL k q=true -> mark0 k (S q)<=lin3e9_unit.AP (upk k).
Proof.
 intros K H. apply (lin3w23_marker.kept true k q ltac:(lia)). rewrite measured_eq.
 change (lin3h68_root.seedFactor true) with 16336.
 unfold turnsOKL,chargeL in H. apply Z.ltb_lt in H. lia.
Qed.
Theorem kept_at_last k : (9<=k)%nat -> mark0 k (Q k)<=lin3e9_unit.AP (upk k).
Proof.
 intro K. pose proof (turn_late k ltac:(lia)) as L.
 pose proof (proj2 (turn_cutL k) (Q k-1)%nat ltac:(lia)) as Ok.
 pose proof (kept_before k _ ltac:(lia) Ok) as H. replace (S (Q k-1)) with (Q k) in H by lia. exact H.
Qed.
Theorem fee_next k : (9<=k)%nat -> 5*(266864896*Y k)<=2^pK k -> mark0 k (S (Q k))-lin3e227_upper.tollL (upk k)<=64*lin3e93_sweep.p4 (upk k).
Proof.
 intros K H. apply (lin3w23_marker.fee_cap true k (Q k) ltac:(lia)). rewrite measured_eq.
 change (lin3h68_root.seedFactor true) with 16336. lia.
Qed.
End lin3xw5_facts.

Module lin3ya7_step.
(* A single row guard and suffix reader cover immediate and late returns. *)
Import Individual62 lin3r_rules lin3b2_rle lin3e41_tow lin3e20_zone lin3e221_loop lin3e223_place lin3ya7_exit.
Local Notation rearAfter := lin3e716_iter.rearAfter.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
(* One extra turn of width covers every root slot, including the
   longer word left when a contact is missed. *)
Definition rootSlack n := upn n+3.
Definition footConc n CR h (Br:list run->list run) (f:lin3i42_link.gfront) mm q s : Prop :=
 exists obj len e q',lin3i03_meter.StepM s obj len e /\ lin3i42_link.stateG 10 (Pnx (upn n)) f q' e /\
  q<=q'+1 /\ q'<=q+(rowGrow (d0 n) (r0 n) CR mm+rootSlack n) /\ q+(mm-CR)*(upn n+3)<=q'+1 /\
  forall T,den (rearAfter (d0 n) (r0 n) CR h (mm-CR) (Br T)) 0inf=obj (den T 0inf).
(* the foot of the root row, below its passes *)
Definition rootFoot (n CR h:nat) (Br:list run->list run) (f:lin3i42_link.gfront) : Prop := forall mm fr q s,
 CR<mm -> fr<>FV -> lin3h97_row.rowOK (d0 n) (r0 n) CR ->
 lin3v13_scan.guardsV (d0 n) (r0 n) CR h (mm-CR) ->
 Pnx (upn n)+39<=q -> q+(rowGrow (d0 n) (r0 n) CR mm+rootSlack n)+3<=limit (upn n) ->
 lin3i47_metfront.frontR 9 (upn n) fr (q+savedAt n CR h mm) s -> footConc n CR h Br f mm q s.
(* The free suffix is M X on entry, M1 X on refusal. Only the third-turn
   case visits the next row, otherwise the root accepts any suffix unchanged. *)
Definition rootLawOn (n C CR h:nat) (Br:list run->list run) (f:lin3i42_link.gfront)
 (M M1:list run->list run) : Prop :=
 readyAt n CR h /\ h<=CR/2+1 /\ lin3e725_tag.pricesFit (d0 n) (r0 n) CR h /\
 (forall X c,lin3e786_clock.arrivedO true n C (M X) c -> exists c1,c -[tm]->* c1 /\ refusedAt n CR h (Br (M1 X)) c1) /\
 rootFoot n CR h Br f.
Section Guard.
Variables (n CR h L:nat).
Local Notation ka := (level n).
Hypothesis K : 5<=ka.
Hypothesis RR : readyAt n CR h.
Hypothesis Tags : lin3e725_tag.pricesFit (d0 n) (r0 n) CR h.
Hypothesis Late : CR<=L.
Hypothesis Last : lin3f27_link.feeBound (d0 n) (r0 n) L.
Hypothesis Big : 2*(8*ka+64)<=CR.
Lemma pl0 : lin3e725_tag.plainRow (d0 n) (r0 n).
Proof. exact (lin3e735_plain.plain_root true ka (Nat.lt_le_incl _ _ K)). Qed.
Theorem guard_any :
 lin3h97_row.rowOK (d0 n) (r0 n) CR /\
 lin3v13_scan.guardsV (d0 n) (r0 n) CR h (S L-CR) /\
 lin3e725_tag.pricesFit (d0 n) (r0 n) (S L) (savedAt n CR h (S L)).
Proof.
 refine (lin3xf5_scan.root_through ka (r0 n) CR h (S L) K Big ltac:(lia) pl0 (proj1 (proj2 RR)) Tags _).
 replace (S L-1) with L by lia. exact Last.
Qed.
End Guard.
(* The root can trade one more initial marker for a smaller final read.
   This covers a returned slot and the two other root rears. *)
Theorem foot_read n CR h Br f gr :
 h<=CR/2+1 -> h+gr<=CR/2+4*upn n+13 ->
 (128<=upn n -> lin3xv7_root.readP 1 9 (upn n) Br f gr) -> rootFoot n CR h Br (f,3).
Proof.
 intros Hh Gr Rd mm fr q s Um Nf Ok Gd L1 H1 (b & F).
 unfold footConc,rootSlack,lin3f27_link.rowGrow in *. unfold savedAt in F.
 change (dP (d0 n)) with (upn n) in *.
 pose proof (proj1 Ok) as L. change (dP (d0 n)) with (upn n) in L.
 remember (mm-CR) as t eqn:Et. assert (T0:0<t) by lia.
 destruct (lin3v13_scan.rewind_read _ _ CR h t 9 fr q b s Br gr (lin3i42_link.stateG 10 (Pnx (upperP (level n))) (f,3)) T0 ltac:(unfold lin3f10_guard.rOK;lia) Ok Nf Gd ltac:(unfold Pnx in L1;lia)
   ltac:(change (dP (lin3e257_measured.lowD (level n) 3)) with (upperP (level n));lia) F) as (o & l & e & q' & Run & M & A & B & D).
 { change (dP (lin3e257_measured.lowD (level n) 3)) with (upperP (level n)). intros e E. exact (lin3v13_scan.at_size _ _ _ _ _ (Rd L (q+t*((upperP (level n))+3)+h) e ltac:(change (Z.to_nat (9-536870912)) with 0;unfold Pnx in *;lia) ltac:(lia) E)). }
 change (dP (lin3e257_measured.lowD (level n) 3)) with (upperP (level n)) in A,B. exists o,l,e,q'. split;[exact Run|]. split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|exact D].
Qed.
(* Only the root may lose a cell. *)
Definition winOK (n d CR mm qe g:nat) : Prop := let T:=lin3zh0_arrive.parentP (level n) d in
 (d-2)+(T+39)<=qe /\ 2*T+1<=qe+(mm-CR)*(upn n+3) /\
 qe+g<=16*T /\ qe+g+16<=limit (upn n).
End lin3ya7_step.

Module lin3yb1_own.
(* The root date determines the last call and the zero to three
   visits that follow. Only the exit window depends on row depth. *)
Import lin3e221_loop.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation P0K := lin3e35_kap.P0K.
Definition rootC (k:nat) : nat := lin3h68_root.rootDateL true k.
Definition rootM (k:nat) : nat := (rootC k-12)/4.
Definition rootT (k:nat) : nat := (rootC k-12) mod 4.
Local Opaque lin3h68_root.rootDateL lin3e671_law.rootDate lastTurnL lin3e699_guard.lastTurn P0K.
Section Own.
Variable n:nat.
Local Notation k := (level n).
Local Notation C := (rootC (level n)).
Local Notation m := (rootM (level n)).
Local Notation Q := (lastTurnL (level n)).
Hypothesis K9 : 9<=k.
Lemma own_big : 2*(8*k+64)<=C.
Proof. pose proof (lin3v06_dates.root_big k ltac:(lia)). pose proof (lin3h68_root.date_window true k). unfold rootC. lia. Qed.
Theorem own_date : C=4*m+12+rootT k /\ rootT k<=3.
Proof.
 pose proof own_big as B. unfold rootT,rootM. pose proof (Nat.div_mod_eq (C-12) 4). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia.
Qed.
Definition own_eq := proj1 own_date.
Lemma own_early : C+3<=Q.
Proof. pose proof (lin3e699_bound.root_margin10 k ltac:(lia)). pose proof (lin3h68_root.date_window true k) as W. fold C in W. pose proof (lin3i38_budget.turn_window k). lia. Qed.
Variable z:nat.
Hypothesis Kz : k=z+7.
Local Notation up := (lin3e223_place.upperP k).
Local Notation T := (lin3e41_tow.dP (lin3e584_row.profile k (S z))).
Local Notation lift := (lin3x07_four.qeLift n).
Local Notation h2 := (S (S (lin3h05_origin.pairsO true Q))).
Local Notation turns h := (lin3h94_tail.turnsLeftO true (S n) h).

(* The late exit moves two turns from the final train into the root.
   All outcomes therefore start within the same interval. *)
Lemma short_offset : lin3x07_short.qeShort n=lift+up+2.
Proof.
 clear Kz z K9. pose proof (proj1 (lin3v20_room.line_room n Q (le_n _))) as Room.
 assert (Shift:turns h2=turns (S (S h2))+2) by (apply lin3h94_tail.turns_gap;lia).
 unfold lin3x07_short.qeShort,lin3x07_four.qeLift,lin3e223_place.upperP,lin3e20_zone.Pnx.
 rewrite Shift,Nat.mul_add_distr_r. lia.
Qed.

(* The same price budget as an ordinary stack works already at Q.
   Every actual exit visits the root at least that many times. *)
Theorem own_window CR mm qe g : C<=CR<=S C -> Q<=mm -> lift<=qe<=lift+up+10 ->
 g<=8*T -> lin3ya7_step.winOK n (S (S z)) CR mm qe g.
Proof.
 intros H J E G.
 pose proof (lin3h68_root.date_window true k) as W. fold C in W. pose proof own_early.
 set (u:=turns (S (S h2))).
 assert (Qe:u*(lin3e35_kap.PK k+3)<=qe<=u*(lin3e35_kap.PK k+3)+2*Q+16*(lin3e35_kap.PK k+3)+60).
 { unfold lin3x07_four.qeLift,lin3e227_relay.twoExtra,lin3h05_origin.countO in E.
   change (lin3e368_origin.origin true) with 1 in E. fold u in E.
   unfold lin3e223_place.upperP,lin3e20_zone.Pnx in E. clear - E. lia. }
 destruct (proj2 (lin3w11_size.window true n (S z) Q CR (S (S h2)) ltac:(lia)
   (lin3i38_budget.turn_window k) ltac:(lia) ltac:(lia)
   ltac:(unfold lin3h05_origin.pairsO;cbn [lin3e368_origin.origin];clear;lia)) qe Qe) as (Lo & Hi & Gain & _).
 pose proof (lin3v05_step.limit_top k (S z) ltac:(lia)) as Lim. change (lin3e20_zone.Pnx (lin3e35_kap.PK k)) with up in Lim.
 pose proof (Nat.mul_le_mono_r (Q-CR) (mm-CR) (up+3) ltac:(lia)) as More.
 unfold lin3ya7_step.winOK. cbv zeta. change (lin3zh0_arrive.parentP k (S (S z))) with T. clear - Lo Hi Gain Lim More G. lia.
Qed.
End Own.
End lin3yb1_own.

Module lin3ya7_roots.
(* Both origins reach the first unpaid date C with the actual upper
   tape. The root either keeps this slot or takes one final placement.
   Its return begins at u=C or u=C+1, with the same tape as the read. *)
Import lin3r_rules lin3e221_loop lin3e223_place lin3e259_index lin3e668_law
 lin3e720_land lin3e786_clock lin3e786_fields lin3e729_slots lin3h68_root lin3ya7_step.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation slotG := lin3ya4_miss1.slotG.
Definition rootOutcome o n C x mg (again:bool) u j Br f :=
 let k:=level n in let P:=upperP k in let d:=lin3e257_measured.lowD k 3 in
 let r:=@lin3h15_e504_hist.due o k 0 in
 C<=u<=S C /\ j<=u /\ j<=u/2+1 /\ lin3v13_root.readyO o k u j /\
 (again=true -> f=FE) /\
 (exists lo gr, ((u=C /\ lo=0) \/ (u=S C /\ lo=P+3)) /\
   (if again then 1 else lo)<=gr<=lo+3*P+10 /\ j+gr<=u/2+4*P+13 /\
   lin3xv7_root.readX x mg k Br f gr) /\
 forall R T c,@lin3yc1_form.rowUse o k (finalCall C) again R T -> arrivedO o n C R c ->
   exists dst Y w,c -[tm]->* dst /\ lin3h05_origin.freeAtO o n Y u w dst /\
    lin3e716_rear.kept d r u j Y w (Br T).

Lemma hold_slot o n m t C x mg :
 let k:=level n in
 5<=k -> firstOverL o k C -> rootFirstL o k C -> C=4*m+12+t -> t<=3 ->
 x<=1 -> rOK mg -> rOK (mg+1) ->
 exists j Br f,rootOutcome o n C x mg false C j Br f.
Proof.
 intros k K F Pay E T X R0 R1. set (P:=upperP k).
 set (v:=slotsO o k C). set (j:=markerAt 2 C). set (f:=lin3i43_rslot.slotFront t).
 exists j,(slotRuns P v),f.
 assert (Near:j<=C/2+1).
 { unfold j,markerAt. pose proof (Nat.div_mod_eq C 2). pose proof (Nat.mod_upper_bound C 2 ltac:(lia)).
   pose proof (Nat.Div0.mul_div_le (C+1) 2). lia. }
 split;[lia|]. split;[exact (lin3e669_align.marker_bound C)|]. split;[exact Near|]. split.
 { split;[exact (proj1 (lin3e719_init.initial_marks o k C ltac:(lia) ltac:(lia) (proj1 F)))|].
   exact (proj2 (lin3e716_seed.root_retain o k C C j ltac:(lia) F (or_introl (conj Pay (conj eq_refl eq_refl))))). }
 split;[discriminate|]. split.
 - exists 0,(slotG x P v). split;[left;split;reflexivity|].
   pose proof (lin3ya4_miss1.slotG_le x P v). cbv iota. fold k P. split;[lia|]. split;[lia|].
   destruct (@lin3i43_rslot.root_slot o n m t K T (proj1 F (4*m+11+t) ltac:(lia))) as [Bot Front].
   rewrite (slots_at o n m t C T E) in Bot,Front.
   pose proof (proj1 (lin3e38_lvl.regPL k 1 ltac:(lia))) as L. change (976<=P) in L.
   intros y s Y Lim En. fold k P in Lim.
   exact (lin3ya4_miss1.slot_near x mg P v f X R0 R1 ltac:(lia) Bot Front y s Y ltac:(lia) En).
 - intros R U c Eq Arr. change (U=R) in Eq. subst U.
   destruct (landed_fields o n C c R ltac:(lia) F Arr) as (G & a & b & Vis & _ & I & At).
   exists c,R. eexists. split;[constructor|]. split;[exact At|].
   unfold v. fold k in Vis. rewrite Vis. exact (lin3e716_fields.root_kept _ _ _ _ G a b R I).
Qed.

Lemma place_slot o n m t C x mg again :
 let k:=level n in
 @lin3yc1_form.rootDay o n m t C -> @lin3yc1_form.rootTurn o again x mg n m t C ->
 exists j Br f,rootOutcome o n C x mg again (S C) j Br f.
Proof.
 intros k (K & F & Big & E & T) (j & G & a & b & Br & f & gr & J & Slot & Visit & Read & Fr & L & U & Costs).
 exists j,Br,f. fold k in K,F,Big,L,U.
 assert (Half:markerAt 2 C=S C/2) by (unfold markerAt;rewrite Nat.add_1_r;reflexivity).
 assert (JC:j<=C) by (pose proof (Nat.Div0.mul_div_le (S C) 2);lia).
 split;[lia|]. split;[lia|]. split;[lia|]. split.
 { split;[exact (lin3e725_tag.tags_before _ _ _ _ (lin3e735_plain.plain_root o k ltac:(lia)) JC Costs)|].
   exact (proj2 (lin3e716_seed.root_retain o k C (S C) j ltac:(lia) F ltac:(right;split;[reflexivity|lia]))). }
 split;[exact Fr|]. split.
 - exists (upperP k+3),gr. fold k. split;[right;split;reflexivity|]. split;[lia|]. split;[lia|exact Read].
 - intros R V c Call Arr.
   destruct (landed_fields o n C c R ltac:(lia) F Arr) as (G' & a' & b' & Vis & Fu & Old & At).
   rewrite <-(slots_at o n m t C T E),Slot in Vis. injection Vis as EG Ea Eb. subst G' a' b'.
   replace (finalCall C) with m in Call by (unfold finalCall;apply (Nat.div_unique _ 4 _ t);lia).
   destruct (Visit Fu Old R V Call) as (w & Y & Act & New).
   rewrite lin3e669_origin.origin_cash in Act by lia. rewrite (@lin3h15_e525_plan.amount_at o) in Act.
   destruct (lin3e673_free.free_walkO o n R C _ c Y w
      (lin3h52_chain.paid_room o n (C-1) C ltac:(lia) ltac:(lia) (proj1 F (C-1) ltac:(lia))) At Act)
     as (dst & Go & End).
   exists dst,Y,w. exact (conj (progress_evstep _ _ _ Go) (conj End New)).
Qed.

(* On a line, continue with this row up to the first refusal. *)
Lemma line_law n C again u j Br f M M1 :
 5<=level n -> firstOverL true (level n) C -> u<lin3h92_meter.lastTurnL (level n) ->
 rootOutcome true n C 1 9 again u j Br f ->
 (forall X,@lin3yc1_form.rowUse true (level n) (finalCall C) again (M X) (M1 X)) ->
 rootLawOn n C u j Br (f,3) M M1.
Proof.
 intros K F Late (Range & _ & Near & [Tags Keep] & _ & (lo & gr & _ & _ & Cost & Read) & Run) Change.
 assert (Rd:lin3x03_root.readyAt n u j).
 { split;[pose proof (lin3x03_site.date_early n C K (proj1 F) (proj2 F));lia|exact (conj Keep Late)]. }
 split;[exact Rd|]. split;[exact Near|]. split;[exact Tags|]. split.
 - intros X c Start. destruct (Run _ _ _ (Change X) Start) as (mid & Y & w & Go & At & Old).
   destruct (lin3x08_root.to_refusal n u K j Y w mid _ Rd At Old) as (dst & Rest & End).
   exists dst. exact (conj (evstep_trans _ _ _ _ Go Rest) End).
 - exact (foot_read n u j Br f gr Near Cost (fun _=>Read)).
Qed.
End lin3ya7_roots.

Module lin3yb1_grow5.
(* The shared credit already reserves one root pass. *)
Import lin3e221_loop lin3e41_tow.
Lemma root_budget n CR QE : 9<=level n ->
 lin3yb1_own.rootC (level n)<=CR<=S (lin3yb1_own.rootC (level n)) ->
 lin3h92_meter.lastTurnL (level n)<=QE<=S (lin3h92_meter.lastTurnL (level n)) ->
 let k:=level n in 4*S (lin3yb1_own.rootM k)+8<=CR /\
 QE*(lin3e223_place.upperP k+4)<=15*dP (lin3e584_row.profile k (k-6)).
Proof.
 intros K9 Hc Hq k. fold k in Hc,Hq,K9. split.
 - pose proof (lin3yb1_own.own_eq n K9) as E. fold k in E. lia.
 - pose proof (lin3i38_budget.turn_window k).
   apply lin3v06_dates.initial_credit;lia.
Qed.
End lin3yb1_grow5.
