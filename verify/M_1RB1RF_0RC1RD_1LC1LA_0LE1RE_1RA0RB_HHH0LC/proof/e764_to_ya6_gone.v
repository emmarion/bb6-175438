(* 11 former files, each a module of its old name. *)
From L3 Require lin3w11_mass lin3e35_kap.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle d25_to_s5_absorb e107_to_e472_return e108_to_xv8_fall e110_to_e766_turn e122_to_i44_rear
 e12_to_e12_place e131_to_f79_base e134_to_i06_rear e221_to_e308_gate e235_to_x75_room e237_to_xx0_contact e270_to_e615_leaf e27_to_e38_up e311_to_e525_entry
 e318_to_i23_rows e331_to_e709_stage e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen
 e495_to_e498_short e556_to_i44_tape e573_to_e601_four e623_to_w03_size e702_to_xd9_head e724_to_xv5_poly e726_to_xu2_inst e768_to_ya5_kstop e83_to_e105_model
 e84_to_e734_frozen e9_to_e16_pi ex4_to_xp0_read exi_to_xx3_fit exv_to_exv_dates exv_to_exv_law exv_to_zg_exit f01_to_xw2_walk f10_to_f10_stage
 f57_to_xw7_clock f80_to_xv9_deep h95_to_xx3_read v06_to_x47_face xe2_to_xy4_adic.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.

Module lin3xw3_low.
Import lin3xw7_top.
Lemma date k U i : dated k U -> i+5<=k -> lin3xw7_clock.dateOK k (S i) (U i).
Proof.
 intros D I. specialize (D i ltac:(lia)). unfold lin3xw7_clock.dateOK.
 replace (k-4-i) with (S (k-4-S i)) in D by lia. rewrite Nat.pow_succ_r' in D. lia.
Qed.
End lin3xw3_low.

Module lin3xu0_state.
Import lin3xu0_row.
Definition raisedOK k j := lin3f27_link.feeBound (rD k j) (rR k j) (rM k j).
End lin3xu0_state.

Module lin3v23_rowt.
(* The exit at the last slot. Arriving at F1 makes the older word
   alone turn to FV. The other slots have their usual exits. *)
Import lin3f27_link.
Definition botFront4 fr (v:lin3e257_budget.fields) :=
 let '(_,_,a,b):=v in
 match a,b with None,Some _=>match fr with F1=>FV | _=>F1 end | _,_=>botFront fr v end.
End lin3v23_rowt.

Module lin3ze2_plain.
(* The two possible arrivals at the last slot. Both register heads obey
   these bounds. The cost tests and the content of the slot are the same. *)
Import lin3b2_rle lin3e20_zone lin3e105_skel lin3e123_tg lin3e718_object lin3e331_unit lin3e525_tick lin3e714_train lin3e714_step lin3e729_slots
 lin3e93_sweep lin3f10_guard lin3f23_read lin3f27_link lin3i03_meter lin3i42_link lin3xu3_core lin3v23_rowt.
Local Opaque p4.
Definition readable P v :=
 botOKG P (FE,3) v /\ botG (FE,3) v=(botFront FE v,3).

Lemma read_E x mg P v : x<=1 -> rOK mg -> rOK (mg+1) -> 128<=P -> readable P v ->
 readG (frontX x mg P) x (3*P+9) (3*P+12) P mg (botFront FE v) (slotRuns P v).
Proof.
 intros X R R1 L (Bg & Fr) y s Lo Hi H.
 destruct (lin3ya4_miss1.slot_near x mg P v _ X R R1 L Bg Fr y s Lo ltac:(lia) H)
   as (o & l & e & Run & M & D).
 pose proof (lin3ya4_miss1.slotG_le x P v).
 exists o,l,e,(y+lin3ya4_miss1.slotG x P v). split;[exact Run|]. split;[exact M|].
 split;[lia|]. split;[lia|exact D].
Qed.

Lemma read_F1 x mg P v :
 x<=1 -> rOK mg -> rOK (mg+1) -> 128<=P -> readable P v ->
 readG (at0 x mg P F1) x (3*P+9) (3*P+12) P mg (botFront4 F1 v) (slotRuns P v).
Proof.
 intros X R R1 L (Bg & Fr) q s Lo Hi H.
 destruct (lin3ya4_miss1.slot_both true x mg P v _ q s X R R1 L Bg Fr Lo ltac:(lia) H)
   as (o & l & e & Run & M & D).
 assert (F:lin3ya4_miss1.afterSlot true v=botFront4 F1 v) by (destruct v as [[[n G] [a|]] [b|]];reflexivity).
 assert (A:lin3ya4_miss1.slotStep true x P v<=3*P+9).
 { destruct v as [[[n G] [a|]] [b|]].
   all: cbn [lin3ya4_miss1.slotStep lin3ya4_miss1.leadFront lin3exi_bottom.offset lin3ya4_miss1.wordStep];lia. }
 rewrite F in M. do 4 eexists. split;[exact Run|]. split;[exact M|]. split;[lia|]. split;[lia|exact D].
Qed.
Import lin3e41_tow lin3e725_tag lin3e766_roll.
Definition edgeF (f f1 fr:front) := match fr with F1=>f1 | _=>f end.

(* The first marker absorbs FV for free. All the other markers count one.
   The suffix is arbitrary, provided its two possible arrivals are known. *)
Lemma prefix head mg P gs h S0 f f1 fr q s gr rm :
 128<=P -> 1<=h -> length gs=h -> Forall (lin3e715_saved.taggedGap P) gs ->
 readG (frontX head mg P) head gr rm P mg f S0 ->
 readG (at0 head mg P F1) head gr rm P mg f1 S0 ->
 rOK mg -> 64<=q -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q+h-gapAdj fr h ->
 q+h+rm<=limit P -> at0 head mg P fr q s ->
 exists o l e y,StepM s o l e /\ at0 head (mg+1) (Pnx P) (edgeF f f1 fr) y e /\
 q+h-gapAdj fr h<=y+1 /\ y<=q+h+gr /\
 forall T,den (trailRuns gs (S0 T)) 0inf=o (den T 0inf).
Proof.
 intros L H1 Len Tags E F R Lo64 Lo Hi H.
 destruct (gaps_head head mg P fr _ q s (proj1 R) L Tags Lo64 ltac:(rewrite Len;lia) H)
   as (a & Run & At).
 rewrite Len in At.
 assert (Read:readG (at0 head mg P (afterGaps fr h)) head gr rm P mg (edgeF f f1 fr) S0).
 { destruct h;[lia|]. destruct fr;[|exact F|];
     intros w b Low High B;exact (E w b Low High (or_introl B)). }
 destruct (Read (q+h-gapAdj fr h) a Lo ltac:(lia) At)
   as (o & l & e & y & Last & M & A & B & D).
 do 2 eexists. exists e,y. split;[exact (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ Run) Last)|].
 split;[exact M|]. split;[exact A|]. split;[lia|].
 intro T. rewrite trailRuns_den,markers,D. reflexivity.
Qed.

Theorem without_turn head d r u h S0 f f1 mg fr q s gr rm :
 let P:=dP d in
 128<=P -> 2<=h -> pricesFit d r u h ->
 readG (frontX head mg P) head gr rm P mg f S0 ->
 readG (at0 head mg P F1) head gr rm P mg f1 S0 ->
 rOK mg -> 64<=q -> Z.to_nat (mg-536870912)+(Pnx P+37)<=q+h ->
 q+h+rm<=limit P -> at0 head mg P fr q s ->
 exists o l e y,StepM s o l e /\ at0 head (mg+1) (Pnx P) (edgeF f f1 fr) y e /\
 q<=y<=q+h+gr /\ forall T,den (afterPasses d r u h u (S0 T)) 0inf=o (den T 0inf).
Proof.
 intros P L H2 (Len & Tags) E F R Lo64 Lo Hi H.
 pose proof (gapAdj_le fr h) as Adj.
 destruct (prefix head mg P _ h S0 f f1 fr q s gr rm L ltac:(lia) Len Tags E F R Lo64
   ltac:(lia) Hi H) as (o & l & e & y & Run & M & A & B & D).
 exists o,l,e,y. split;[exact Run|]. split;[exact M|]. split;[lia|].
 unfold afterPasses. rewrite Nat.sub_diag. exact D.
Qed.
End lin3ze2_plain.

Module lin3xy0_link.
(* A row stores its slot at the cut x or at x+1, then runs one turn
   per date until its deadline. The same description covers both heads. *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e659_bound lin3e716_iter lin3e766_roll lin3e725_tag lin3f10_guard lin3f80_f55_rows lin3xu3_core.
Local Notation limit := lin3e714_train.limit.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Opaque wideMarker.
Definition deadline m (b:bool) := if b then S m else m.
Definition next (short:bool) (f f1:lin3f27_link.front) (b:bool) fr :=
 if short then if b then f else lin3ze2_plain.edgeF f f1 fr else f.

Definition readAt P c (b:bool) advance bound fr fo B : Prop :=
 forall mg q s,(1<=mg)%Z -> 64<=q ->
 Z.to_nat (mg-536870912)+(Pnx P+37)<=q+advance*(P+3) ->
 q+bound+4<=limit P -> at0 (head c) mg P fr q s ->
 exists o l e y,lin3f79_base.StepOKL s o l e /\
   at0 (head c) (mg+1) (Pnx P) fo y e /\
   q+(if b then P+2 else 0)<=y<=q+bound /\
   forall T,den (B T) 0inf=o (den T 0inf).

Definition atDate d r u a slot t (T:list lin3b2_rle.run) := afterPasses d r a (u/2) t (slot T).
Definition stepAt d r u a S0 t := forall T,
 lin3e672_lean.walks (dP d) (lin3e570_row.rowIn d r t) [] (atDate d r u a S0 t T) []
   (atDate d r u a S0 (S t) T).

(* A marker in the reader's range is already large enough for a turn. *)
Lemma intact_of_tags d r a h : 128<=dP d -> pricesFit d r a h -> lin3e664_solid.intact d r a h.
Proof.
 intros Big [_ Fit]. unfold lin3e594_prefix.passGaps,lin3e11_inv.gapsOf in Fit.
 rewrite Forall_map in Fit. eapply Forall_impl;[|exact Fit].
 intros x [[L _] _]. pose proof (lin3x11_debris.p4_mono 7 (dP d) ltac:(lia)) as Bound.
 change (16384<=lin3e93_sweep.p4 (dP d))%Z in Bound. lia.
Qed.

Section Read.
Variables (d:ldat) (r:Z) (x m:nat).
Local Notation h := (x/2).
Local Notation P := (dP d).
Definition height (c b:bool) :=
 let g:=rowGrow d r x (deadline m b) in if andb b (negb c) then S g else g.
Definition rowRead a c b S0 f f1 fr :=
 readAt P c b (deadline m b-S x) (height c b) fr (next (a=?m) f f1 b fr)
   (atDate d r x a S0 (deadline m b)).
Definition rowLaw a b S0 f f1 :=
 (forall t,a<=t<deadline m b -> stepAt d r x a S0 t) /\
 forall c fr,(b=true -> fr<>FV) -> rowRead a c b S0 f f1 fr.

(* Only the extra turn can end without a surviving marker. The
   price condition is independent of the head and the front. *)
Definition lastOK (b:bool) :=
 if b then lin3f27_link.feeBound d r m else 0<wideMarker d r (m-1).
(* Neither the deadline nor the head occurs in this invariant. *)
Definition turns a := plainRow d r /\ lin3e318_three.rapid d /\
 lin3e695_drop.linedUp d /\ lin3f56_lean.clearOK d r a /\ (50<=dlam d)%Z /\
 forall t,canKeep d r (a+t) (savedCount d r a h t).
Lemma latest a M : a<M -> savedCount d r a h (M-a)=wideMarker d r (M-1).
Proof.
 intro L. replace (M-a) with (S (M-a-1)) by lia. cbn [savedCount]. f_equal. lia.
Qed.
Lemma scan c b a fr mg q s : let M:=deadline m b in
 9<=x -> x<=a -> a<=m -> a<M -> pricesFit d r a h -> turns a -> lastOK b -> (b=true -> fr<>FV) ->
 rOK mg -> 64<=q -> q+(M-a)*(P+3)+h+2<=limit P -> at0 (head c) mg P fr q s ->
 exists o l e y,lin3f79_base.StepOKL s o l e /\ frontX (head c) mg P y e /\
   q+(M-a)*(P+3)+h<=y+1 /\ y<=q+(M-a)*(P+3)+h+extra c fr /\
   forall B,den (afterPasses d r a h M B) 0inf=o (den B 0inf).
Proof.
 intros M X Xa Am L Fit (Pl & Rp & Li & Cl & Rate & Keep) Last Nf R0 Q Hi H.
 assert (Final:lin3f27_link.feeBound d r (M-1)).
 { destruct b.
   - change (lin3f27_link.feeBound d r (S m-1)). replace (S m-1) with m by lia. exact Last.
   - exact (lin3xf5_scan.visible_fee d r (m-1) Rp Last). }
 destruct (lin3xf5_scan.through d r a h M Pl Rp Rate Li Cl ltac:(lia) L Keep Fit Final) as (Ok & G & Tg).
 refine (pass_front c mg d r a h M fr q s R0 Ok L G Tg _ Q Hi H).
 destruct b;[right;exact (Nf eq_refl)|left;rewrite latest by lia;exact Last].
Qed.

(* Moving the slot forward one date buys exactly one turn of work. *)
Definition credit a := (a-x)*(P+3)+3*P+10.
Theorem read_slot a b S0 f f1 gr rm :
 9<=x -> 128<=P -> x<=a<=S x -> a<=m -> pricesFit d r a h ->
 (a<deadline m b -> turns a) -> (a<deadline m b -> lastOK b) ->
 gr<=credit a -> rm<=credit a+2 ->
 (forall c mg,rOK mg -> rOK (mg+1) ->
   readG (frontX (head c) mg P) (head c) gr rm P mg f S0 /\
   readG (at0 (head c) mg P F1) (head c) gr rm P mg f1 S0) ->
 rowLaw a b S0 f f1.
Proof.
 intros X Big Aa Am Fit Path Final Gr Rm Rd. split.
 { intros t J T. destruct (Path ltac:(lia)) as (Pl & Rp & Li & _ & _ & Keep).
   exact (lin3e771_walk.next_pass d r a h t (S0 T) (proj1 Pl) Rp Li (proj1 J)
     (fun _=>intact_of_tags _ _ _ _ Big Fit) Keep). }
 intros c fr Nf mg q s R Q Lo Hi H.
 set (M:=deadline m b) in *.
 assert (R0:rOK mg) by (unfold rOK;lia).
 destruct (Rd c mg R0 ltac:(unfold rOK;lia)) as (Eread & Fread).
 assert (H2:2<=h) by (apply Nat.div_le_lower_bound;lia).
 assert (AM:a<=M) by (unfold M,deadline;destruct b;lia).
 pose proof (Nat.mul_le_mono_r (M-S x) (M-a) (P+3) ltac:(lia)) as Turns.
 assert (Growth:rowGrow d r x M=savedCount d r x h (M-x)+(M-a)*(P+3)+h+credit a).
 { assert (Cost:(M-x)*(P+3)=(M-a)*(P+3)+(a-x)*(P+3))
     by (rewrite <-Nat.mul_add_distr_r;f_equal;lia).
   unfold rowGrow,credit. rewrite Cost. lia. }
 assert (Height:rowGrow d r x M<=height c b)
   by (unfold height;fold M;destruct (andb b (negb c));lia).
 destruct (Nat.eq_dec a M) as [Eq|Lt].
 - assert (E:b=false) by (unfold M,deadline in Eq;destruct b;[lia|reflexivity]).
   subst b. change (a=m) in Eq.
   replace (M-a) with 0 in Turns,Growth by (unfold M,deadline;lia).
   rewrite Nat.mul_0_l in Turns,Growth.
   destruct (lin3ze2_plain.without_turn (head c) d r a h S0 f f1 mg fr q s gr rm
     Big H2 Fit Eread Fread R0 Q ltac:(lia) ltac:(lia) H)
     as (o & l & e & y & Run & At & Y & Out).
   exists o,l,e,y. split;[exact Run|]. split.
   + unfold next. rewrite (proj2 (Nat.eqb_eq _ _) Eq). exact At.
   + split;[lia|]. intro T. unfold M,deadline. rewrite <-Eq. exact (Out T).
 - assert (L:a<M) by lia. pose proof (Path L) as Ok. pose proof (Final L) as Last.
   destruct (scan c b a fr mg q s X (proj1 Aa) Am L Fit Ok Last Nf R0 Q ltac:(unfold credit in *;lia) H)
     as (o1 & l1 & e1 & w & Run1 & Arr & W1 & W2 & D1).
   assert (Space:q+(M-a)*(P+3)+h+extra c fr+credit a<=q+height c b).
   { assert (Pos:b=false -> 0<savedCount d r x h (M-x)).
     { intro E. rewrite latest by lia. subst b. exact Last. }
     assert (Adj:extra c fr<=1) by (destruct c,fr;cbn [extra];lia).
     unfold height. fold M. rewrite Growth. destruct b.
     - destruct c;[replace (extra true fr) with 0 by (destruct fr;reflexivity)|];cbn [andb negb];lia.
     - specialize (Pos eq_refl). cbn [andb]. lia. }
   destruct (Eread w e1 ltac:(lia) ltac:(lia) Arr)
     as (o2 & l2 & e & y & Run2 & At & Y1 & Y2 & D2).
   do 2 eexists. exists e,y. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|].
   split.
   + assert (Next:next (a=?m) f f1 b fr=f).
     { unfold next. destruct b;[destruct (a=?m);reflexivity|]. change (a<m) in L.
       rewrite (proj2 (Nat.eqb_neq a m) ltac:(lia)). reflexivity. }
     rewrite Next. exact At.
   + pose proof (Nat.mul_le_mono_r 1 (M-a) (P+3) ltac:(lia)).
     split;[destruct b;lia|]. intro T. unfold atDate. rewrite D1,D2. reflexivity.
Qed.

End Read.
End lin3xy0_link.

Module lin3xt0_krow.
(* The original slot. A paid turn supplies both the forward pass
   and the saved-marker invariant used by the reader. *)
Import List lin3e41_tow lin3e570_row lin3e565_seed lin3e565_tail lin3e729_caller lin3e729_slots lin3f27_link lin3v23_rowt lin3ze2_plain.
Local Opaque rowPrice returnFields lin3e227_upper.tollL.
Theorem read_returned d r u m b :
 let P:=dP d in let v:=returnFields d r u in
 lin3f59_rows.basicRow d r u -> 9<=u -> u<=m ->
 (u<lin3xy0_link.deadline m b ->
   lin3e729_row.readyRow d r u /\ lin3f56_lean.clearOK d r u /\
   (lin3e227_upper.tollL P<=rowPrice d r u)%Z) ->
 (u<lin3xy0_link.deadline m b -> lin3xy0_link.lastOK d r m b) ->
 lin3xy0_link.rowLaw d r u m u b (slotRuns P v) (botFront FE v) (botFront4 F1 v).
Proof.
 intros P v (R & Pl & Fund) U L Path Last.
 assert (Big:128<=P) by (unfold P;pose proof (proj1 (proj1 R));lia).
 pose proof (proj1 (proj2 Pl)) as D4.
 pose proof (lin3e735_read.marker_room d R (lin3e288_class.max_width _ (proj1 (proj1 Pl)))) as Room.
 pose proof (lin3e735_train.original_prices d r u Pl ltac:(lia) Room (Fund (u-1) ltac:(lia))) as Fit.
 refine (lin3xy0_link.read_slot d r u m u b _ _ _ (3*P+9) (3*P+12) U Big ltac:(lia) L Fit _ Last _ _ _).
 - intro Need. destruct (Path Need) as (Rd & Cl & Tl).
   pose proof Rd as (Rate & Rp & Li & _).
   refine (conj Pl (conj Rp (conj Li (conj Cl _)))).
   exact (conj Rate (lin3e771_retry.paid_keep d r u (proj1 Pl) Rd Tl)).
 - unfold lin3xy0_link.credit. rewrite Nat.sub_diag,Nat.mul_0_l. fold P. lia.
 - unfold lin3xy0_link.credit. rewrite Nat.sub_diag,Nat.mul_0_l. fold P. lia.
 - intros c mg R0 R1.
   assert (Sl:readable P v).
   { pose proof (third_tail u U). set (j:=thirdLength u) in *.
     destruct (lin3w12_rowg.slot_any d r j (u-thirdDate j) u R D4
       (proj1 (proj2 (proj1 (proj1 Pl)))) ltac:(lia) ltac:(lia)
       (fun a=>lin3i12_fee.basic_early d r u a Pl Fund)) as (Ok & Out).
     split;[exact Ok|]. fold v in Out.
     destruct v as [[[n G] [y|]] [g|]];try reflexivity. now inversion Out. }
   assert (D:lin3f80_f55_rows.head c<=1) by (destruct c;cbn [lin3f80_f55_rows.head];lia).
   exact (conj (read_E _ mg P _ D R0 R1 Big Sl) (read_F1 _ mg P _ D R0 R1 Big Sl)).
Qed.
End lin3xt0_krow.

Module lin3xv4_state.
(* A single composition law for ordinary rows and the line. *)
Import lin3e20_zone lin3f27_fold lin3xu0_state lin3xv4_link.
(* Compose the reader of the first row with the remaining stack.
   The upper bound adds. The lower bound of the first row survives. *)
Lemma stack_cons P c b b1 n g h advance f mid out B C :
 128<=P -> lin3xy0_link.readAt P c b advance g f mid B ->
 stackRead (Pnx P) c b1 n h mid out C ->
 stackRead P c b (S n) (g+h) f out (fun T=>B (C T)).
Proof.
 intros Big Row Tail mg q s M Lo Hi At. cbn [liftP] in Lo|-*.
 replace (mg+Z.of_nat (S n))%Z with (mg+1+Z.of_nat n)%Z in Lo|-* by lia.
 pose proof (lin3i49_form.lift_le n (Pnx P)) as LL.
 pose proof (lin3i49_form.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as LM.
 destruct (Row mg q s M ltac:(unfold Pnx in LL,Lo;lia)
   ltac:(apply Nat.le_trans with q;[lia|apply Nat.le_add_r]) ltac:(lia) At)
   as (o & l & e & y & R & E & W & D).
 destruct (Tail (mg+1)%Z y e ltac:(lia) ltac:(lia) ltac:(lia) E)
   as (o' & l' & e' & y' & R' & E' & W' & D').
 do 3 eexists. exists y'. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ R R')|].
 split;[exact E'|]. split;[clear - W W';lia|]. intro T. rewrite D,D'. reflexivity.
Qed.
Lemma stack_empty P c b f : stackRead P c b 0 0 f f (fun T=>T).
Proof.
 intros mg q s _ _ _ At. do 2 eexists. exists s,q.
 split;[exact (lin3f79_base.vtrainC_okL [] s s eq_refl)|].
 rewrite Z.add_0_r. split;[exact At|]. split;[lia|reflexivity].
Qed.
End lin3xv4_state.

Module lin3xf4_slot.
(* The slot of a row left unpaid at an even date, for any row d r and any first date S (thirdDate j). *)
(* the slot itself; from the date alone (spent_even) *)
Import List lin3e669_align lin3e722_cap lin3e723_intro lin3e565_tail lin3e566_core lin3e565_seed lin3e570_row lin3e41_tow lin3m2_ahalf lin3r13_psi lin3e9_unit
 lin3e20_zone lin3e38_lvl lin3e93_sweep lin3e725_tag lin3e570_block lin3e722_price lin3e566_stream lin3e288_reserve lin3e570_slots lin3e42_fast lin3e27_merge
 lin3e724_tok lin3e565_pass lin3e34_tr lin3f27_link lin3e767_fund.
Local Opaque p4.
Theorem spent_paid d r j : let P:=dP d in let x:=S (thirdDate j) in
 lin3e725_tag.plainRow d r -> RegA P -> (2<=dlam d)%Z -> (forall i,1<=i<x -> lin3e722_price.earlyPrice P (rowPrice d r i)) ->
 (0<=rowPrice d r x<=11*4^Z.of_nat P)%Z ->
 lin3i42_link.botOKG P (FE,3) (lin3f34_rows.paidFields P (rowPrice d r x) (slotFee d r x)).
Proof.
 intros P x Pl R L2 Pay Yb.
 pose proof (proj1 (proj2 Pl)) as D. fold P in D.
 assert (Tj:thirdLength x=j).
 { unfold x,thirdLength,thirdDate. pose proof (Nat.div_mod (S (9+4*j)-9) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (S (9+4*j)-9) 4 ltac:(lia)). lia. }
 assert (Y:x=S (thirdDate j)) by reflexivity.
 assert (Ym:(rowPrice d r x mod 4=3)%Z).
 { exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)). }
 assert (H4:thirdDate j=localDate j+4) by (unfold thirdDate,localDate;lia).
 pose proof (returned_band P _ _ _ R D (Pay (S (localDate j)) ltac:(lia)) (Pay (S (S (localDate j))) ltac:(lia)) (Pay (localDate j+3) ltac:(lia))) as B.
 unfold lin3f34_rows.paidFields,lin3e767_walk.spentSlot,slotFee. cbv zeta. rewrite Tj. fold P.
 rewrite <-save_form. refine (lin3xv5_poly.word_slot P _ _ _ _ R D
   (Pay (thirdDate j) ltac:(unfold x,thirdDate;lia)) Yb Ym _).
 rewrite <-(kept_gap d r j L2). unfold keptAt,feeAt,returnGap. fold P.
 change 2%N with (Z.to_N 2). rewrite <-Z2N.inj_sub by lia.
 eexists. split;[exact B|reflexivity].
Qed.
Theorem spent_even d r x : lin3e725_tag.plainRow d r -> RegA (dP d) -> (2<=dlam d)%Z -> (forall i,1<=i<x -> lin3e722_price.earlyPrice (dP d)
   (rowPrice d r i)) ->
 12<=x -> x mod 4=2 -> (rowPrice d r x<lin3e227_upper.tollL (dP d))%Z ->
 lin3i42_link.botOKG (dP d) (FE,3) (lin3f34_rows.paidFields (dP d) (rowPrice d r x) (slotFee d r x)).
Proof.
 intros Pl R L2 Pay X12 M4 Tl. pose proof (spent_paid d r (thirdLength x)) as C.
 assert (Y:x=S (thirdDate (thirdLength x))).
 { unfold thirdLength,thirdDate. pose proof (Nat.div_mod x 4 ltac:(clear;lia)). pose proof (Nat.div_mod (x-9) 4 ltac:(clear;lia)).
   pose proof (Nat.mod_upper_bound (x-9) 4 ltac:(clear;lia)). lia. }
 cbv zeta in C. rewrite <-Y in C. apply (C Pl R L2 Pay). pose proof (lin3x04_spent.toll_eleven (dP d) R) as Te. split;[|clear - Te Tl;lia].
 exact (lin3e729_row.price_nonneg d r x (proj1 Pl)).
Qed.
End lin3xf4_slot.

Module lin3xv4_prod.
Import List lin3e659_bound lin3e257_measured lin3e41_tow lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e699_guard lin3e671_law lin3e223_place
 lin3e35_kap lin3e504_hist lin3e716_iter lin3xt2_prod.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation siteR := lin3xs4_stop.siteR.
Local Opaque wideMarker rootDate rearAfter upperP lastTurn.
Section Product.
Variable n0:nat.
(* The same two or more rows for every contact, including depth zero. *)
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Local Notation P := (upperP k).
Definition rowsAt i (f:lin3f27_link.front) (B:list run->list run) : Prop :=
 let T0:=dP (profile k i) in exists gr fl b,gr<=9*T0 /\
 lin3xv4_link.stackRead (Pnx P) true b (2+i) gr f fl B.
Theorem to_contact i j R B :
 let T0:=dP (profile k i) in k=i+6 -> lin3xs4_stop.stopAt n i j -> WalkG n0 R -> rowsAt i (gF R) B ->
 forall (c:Q*tape) X,siteR n (rearG n0 R (B X)) c ->
 exists M fl q' e,c -[tm]->+ e /\ 2*T0+1<=q'<=16*T0 /\ lin3v14_face.capF n i M /\
 lin3i44_tape.atGM M (S n) (12+Z.of_nat i) T0 (fl,3) q' X e.
Proof.
 intros T0 K (J & Last & M & fr & qe & Nf & Cap & (S1 & _ & Lo0 & Hi0) & Pass) (U0 & Wk) (gr & fl & b & Gz & Lk) c X Site.
 assert (Ge:6<=k) by lia.
 assert (Uq:gU R<q) by (pose proof (proj1 (lin3f18_sweep.root_before k Ge));lia).
 destruct (Pass (gU R) (gH R) (gB R (B X)) c ltac:(lia) Site) as (mid & Run1 & At).
 pose proof (Wk j J Last) as Wk0.
 set (g:=lin3xt2_prod.walkB n0 R) in *.
 fold T0 in S1,Lo0,Hi0.
 pose proof (lin3v05_step.limit_top k i K) as Lu. fold T0 in Lu. change (Pnx (PK k)) with P in Lu.
 pose proof (lin3i48_shape.lift_contact k i) as Sc.
 pose proof (lin3i49_form.lift_le (2+i) (Pnx P)) as Rf. rewrite Sc in Rf. fold T0 in Rf.
 assert (Bh:qe+g<=5*T0).
 { unfold g,lin3xt2_prod.walkB. clear - Hi0 U0. lia. }
 assert (Bl:2*T0+2<=qe+(S (j-gU R))*(P+3)).
 { pose proof (Nat.mul_le_mono_r (q-rootDate k) (S (j-gU R)) (P+3) ltac:(clear - J U0;lia)) as H. clear - H Lo0. lia. }
 pose proof (lin3i49_form.limit_mono P (Pnx P) ltac:(unfold Pnx;clear;lia)) as LM.
 destruct (lin3xv4_link.sweep qe ((S (j-gU R))*(P+3)) g X Lk At
   ltac:(rewrite Sc;fold T0;clear - S1;lia) ltac:(clear - Bh Lu LM S1 Gz;lia)
   (fun s=>Wk0 fr qe s Nf ltac:(clear - S1 Rf;lia) ltac:(fold g;clear - Bh Lu Rf;unfold Pnx in Rf;lia))) as (e & q' & Run2 & Hi & Lo & End).
 rewrite Sc in End. replace (10+Z.of_nat (2+i))%Z with (12+Z.of_nat i)%Z in End by (clear;lia).
 exists M,fl,q',e. split;[exact (progress_evstep_trans _ _ _ _ Run1 Run2)|].
 split;[clear - Gz Lo Hi Bl Bh;lia|]. split;[exact Cap|exact End].
Qed.
End Product.
End lin3xv4_prod.

Module lin3xw4_row.
(* A row whose price is past the slot marker, at row j of level k.
   landing_of : the landing at size P - 1 exists for such a price up to 9 X. *)
(* the landing at size P - 1 exists from 8 X + 11 P + 95 on *)
Import lin3e41_tow.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Opaque lin3e227_upper.tollL.
Theorem landing_of P y : RegSz P -> 8*4^Z.of_nat P+11*Z.of_nat P+95<=y -> 100*y<=900*4^Z.of_nat P -> lin3xw4_visit.landing P y.
Proof.
 intros R Lo Hi. pose proof (proj1 R) as Big. pose proof (lin3h78_wide.toll_form _ R) as T. pose proof (lin3h78_wide.ap_form _ R) as A.
 pose proof (lin3e108_end.UKg_gen (P-1) ltac:(lia)) as U. rewrite lin3e108_end.UKg_C in U. change (lin3d25_window.UoN (P-1)+lin3s6_kd.KdC (P-1)) with (tollL (P-1)) in U.
 pose proof (lin3e9_inv.AP_closed (P-1) ltac:(lia)) as B. pose proof (lin3e35_cst.kapG_le 3 (P-1)) as Kp.
 rewrite <-(lin3e35_kap.kap_kapG (P-1)) in Kp. pose proof (lin3e35_hcr.pow4_L (P-1)) as L. replace (S (P-1)) with P in L by lia.
 split;[lia|]. split;lia.
Qed.
End lin3xw4_row.

Module lin3ya6_gone.
(* Marker zero on the extra visit to row two under an occupied root. *)
Import lin3e671_law lin3e668_law lin3e223_place.
Local Notation rM := lin3xu0_row.rM.
Local Opaque lin3e671_law.rootDate.
Theorem raised_two k : 6<=k -> rootDate k mod 4=3 -> 16<=rootDate k -> (lin3x05_guard.contact k<=15*4^Z.of_nat (upperP k))%Z -> lin3xu0_state.raisedOK k 0.
Proof.
 intros K M L X. pose proof (lin3exv_dates.extra_root k _ _ K (lin3xu0_row.row_account k 0 ltac:(lia)) M) as Lk.
 unfold lin3xu0_state.raisedOK. cbv zeta. change (rM k 0) with (S (finalCall (rootDate k))).
 exact (lin3exv_edge.extra_case k 0 _ (lin3xu0_row.rD k 0) (lin3xu0_row.rR k 0) _ ltac:(lia) eq_refl Lk X).
Qed.
End lin3ya6_gone.
