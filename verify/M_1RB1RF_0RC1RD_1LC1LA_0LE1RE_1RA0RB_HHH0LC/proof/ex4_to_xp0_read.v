(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle e101_to_i18_meter e110_to_e766_turn e122_to_i44_rear e131_to_f79_base e134_to_i06_rear
 e137_to_e293_walk e20_to_xh4_ser e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e227_to_e373_lift e235_to_x75_room e237_to_xx0_contact
 e270_to_e615_leaf e311_to_e525_entry e318_to_i23_rows e331_to_e709_stage e37_to_e127_toti e39_to_w48_pow e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen e478_to_f03_fits
 e494_to_h10_route e495_to_e498_short e556_to_i44_tape e573_to_e601_four e623_to_w03_size e687_to_i18_cap e702_to_xu6_ser e708_to_v21_tight e724_to_xv5_poly
 e726_to_xu2_inst e74_to_e96_ind e83_to_e105_model e84_to_e734_frozen e89_to_e493_accept e89_to_e701_range e9_to_e16_pi f01_to_xw2_walk
 v06_to_x47_face xm9_to_xs8_wroute.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation hold := lin3e288_reserve.hold.

Module lin3v08_fold.
Import lin3e659_bound lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e699_guard lin3e223_place lin3e35_kap lin3e504_hist lin3e712_rest lin3e93_sweep
 lin3e257_measured lin3e705_end lin3e714_train lin3e715_saved lin3i03_meter.
Local Opaque wideMarker upperP lastTurn previousGaps.
Definition uT n : nat := turnsLeft (S n) (18+4*lastTurn (level n)+2).
Local Transparent upperP.
Lemma big_upper n : 128<=upperP (level n).
Proof. pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(unfold level;lia))). unfold upperP,Pnx,PK. lia. Qed.
Local Opaque upperP.
Lemma pk_low n : 422<=PK (level n).
Proof. pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(unfold level;lia))). unfold PK. lia. Qed.
(* Read the gaps saved at the last turn. As on the line, a register on
   KV takes the first gap as a turn and leaves on KE. *)
Import lin3x03_tape.
Theorem read_gaps n q M fr c w rear (src mid:Q*tape) : let k:=level n in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let j:=lin3e659_bound.wideMarker d r q in
 4<=k -> 64<=w -> w+1+j<=limit (upperP k) -> (fr=lin3f27_link.FV -> c=3 /\ 0<j) ->
 src -[tm]->+ mid -> enteredF M (S n) fr (w+slack fr) c (trailRuns (previousGaps k q) rear) mid ->
 exists dst,src -[tm]->+ dst /\ metAt M (S n) (lin3i47_metfront.frontR 9 (upperP k) (settle fr) (w+j)) (den rear) dst.
Proof.
 intros k d r j K W Lim V Run At.
 destruct (met_entered_frontF M (S n) fr w c d r (S q) j rear mid eq_refl (big_upper n)
   (lin3e735_plain.saved_gaps k q K) V W Lim At) as (dst & R1 & Me).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact Me].
Qed.
End lin3v08_fold.

Module lin3v18_slot.
Import lin3e41_tow lin3e42_fast lin3e9_unit lin3e20_zone lin3e27_merge lin3e525_tick lin3e570_row lin3e93_sweep.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation returnFields := lin3e729_caller.returnFields.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation earlyPrice := lin3e722_price.earlyPrice.
Lemma own_big P b : RegA P -> (0<=b)%Z -> (65*p4 P+4<=Z.of_N (lin3e735_fee.middleFee P b))%Z.
Proof.
 intros R B. pose proof (proj1 (lin3e722_place.gain_band P b R B)).
 unfold lin3e735_fee.middleFee. rewrite p4_eq,Z2N.id by lia. assumption.
Qed.
Lemma pair_hold P n (G g:N) y :
 RegA P -> 128<=P -> lin3e722_place.priceA P G -> (65*p4 P+4<=Z.of_N G)%Z -> (0<=y<=AP P)%Z ->
 lin3e723_intro.priceB P g -> lin3e723_intro.residueB P g=3 ->
 lin3i42_link.botOKG P (FE,3) (n,sixGap P,Some (hold P G y),Some g) /\
 lin3i42_link.botG (FE,3) (n,sixGap P,Some (hold P G y),Some g)=(F1,3).
Proof.
 intros RA Big [[G0 G1] Gr] Lo Y Pb Rb.
 destruct (lin3v15_empty.hold_cap P G y (proj1 RA) ltac:(lia) Y) as [_ [H0 H1]].
 pose proof (lin3v15_empty.hold_res P G y (proj1 RA) ltac:(lia) Y) as Hr.
 split;[|reflexivity].
 split;[reflexivity|]. split;[reflexivity|].
 split;[|exact (conj Pb (conj (proj1 (proj2 RA)) Rb))].
 split;[lia|]. rewrite Hr. exact Gr.
Qed.
Lemma fee_hold P n (G:N) y :
 RegA P -> 128<=P -> lin3e715_saved.taggedGap (Pnx P) G -> (0<=y<=AP P)%Z ->
 lin3i42_link.botOKG P (FE,3) (n,sixGap P,Some (hold P G y),None) /\
 lin3i42_link.botG (FE,3) (n,sixGap P,Some (hold P G y),None)=(FV,3).
Proof.
 intros RA Big [[G0 G1] Gr] Y.
 pose proof (lin3e714_train.big_price P Big) as B.
 pose proof (lin3f54_fee.next_scale P) as S4.
 assert (Lo:(64*p4 P+4<=Z.of_N G)%Z) by lia.
 destruct (lin3v15_empty.hold_cap P G y (proj1 RA) Lo Y) as [_ [H0 H1]].
 pose proof (lin3v15_empty.hold_res P G y (proj1 RA) Lo Y) as Hr.
 split.
 - split;[reflexivity|]. split;[discriminate|]. split;[reflexivity|].
   unfold lin3i42_link.feeRange. lia.
 - cbn [lin3i42_link.botG fst snd]. rewrite Hr,Gr. reflexivity.
Qed.
Section Cross.
Variables (d:ldat) (r:Z) (j:nat).
Hypothesis R : RegA (dP d).
Hypothesis D4 : dP d mod 4=0.
Hypothesis L : (2<=dlam d)%Z.
Theorem cross_word y :
 (forall i,1<=i<thirdDate j+2 -> earlyPrice (dP d) (rowPrice d r i)) -> (0<=y<=AP (dP d))%Z ->
 let '(n,G,_,b):=returnFields d r (thirdDate j+2) in
 lin3i42_link.botOKG (dP d) (FE,3) (S n,sixGap (dP d),Some (hold (dP d) G y),b) /\
 lin3i42_link.botG (FE,3) (S n,sixGap (dP d),Some (hold (dP d) G y),b)=(F1,3).
Proof.
 intros Pay Y.
 destruct (lin3i49_form.slot_word d r j R D4 L Pay) as [Ok _].
 rewrite (lin3i09_fee.fields_word d r j) in Ok |- *.
 destruct Ok as (_ & _ & Ga & Pb & _ & Rb).
 assert (Eb:earlyPrice (dP d) (rowPrice d r (S (thirdDate j)))) by (apply Pay;unfold thirdDate;lia).
 assert (Big:128<=dP d) by (pose proof (proj1 (proj1 R));lia).
 exact (pair_hold (dP d) _ _ _ y R Big Ga (own_big _ _ R (proj1 Eb)) Y Pb Rb).
Qed.
Theorem cross_none y :
 (forall i,1<=i<thirdDate j -> earlyPrice (dP d) (rowPrice d r i)) -> (0<=y<=AP (dP d))%Z ->
 let '(n,G,_,b):=returnFields d r (thirdDate j) in
 lin3i42_link.botOKG (dP d) (FE,3) (S n,sixGap (dP d),Some (hold (dP d) G y),b) /\
 lin3i42_link.botG (FE,3) (S n,sixGap (dP d),Some (hold (dP d) G y),b)=(FV,3).
Proof.
 intros Pay Y.
 destruct (lin3i12_rows.none_bottom d r j R D4 L Pay) as [F T]. rewrite F.
 assert (Big:128<=dP d) by (pose proof (proj1 (proj1 R));lia).
 exact (fee_hold (dP d) _ _ y R Big T Y).
Qed.
End Cross.
Lemma odd_phase x : 9<=x -> x mod 2=1 -> exists j,x=thirdDate j \/ x=thirdDate j+2.
Proof.
 intros L O. exists ((x-9)/4). unfold lin3e565_seed.thirdDate.
 pose proof (Nat.div_mod_eq (x-9) 4) as E. pose proof (Nat.mod_upper_bound (x-9) 4 ltac:(lia)) as B.
 pose proof (Nat.div_mod_eq x 2) as E2.
 assert (H:(x-9) mod 4=0 \/ (x-9) mod 4=1 \/ (x-9) mod 4=2 \/ (x-9) mod 4=3) by lia.
 destruct H as [H|[H|[H|H]]];rewrite H in E;lia.
Qed.
End lin3v18_slot.

Module lin3w12_rowg.
Import lin3e565_seed lin3e41_tow lin3e42_fast lin3e570_row lin3f27_link lin3e729_caller lin3e722_price.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Opaque rowPrice returnFields.
Definition frontOf (s:nat) : lin3f27_link.front := match s with 0=>FE | 1=>FV | _=>F1 end.
Lemma slot_any d r j s u : RegA (dP d) -> dP d mod 4=0 -> (2<=dlam d)%Z -> s<=3 -> u=thirdDate j+s ->
 (forall i,1<=i<u -> earlyPrice (dP d) (rowPrice d r i)) ->
 lin3i42_link.botOKG (dP d) (FE,3) (returnFields d r u) /\
 lin3i42_link.botG (FE,3) (returnFields d r u)=(frontOf s,3).
Proof.
 intros R D4 L S -> Pay. destruct s as [|[|[|[|s]]]].
 - rewrite Nat.add_0_r in *. exact (lin3i49_form.slot_none d r j R D4 L Pay).
 - refine (lin3i12_fee.fee_alone d r (thirdDate j+1) R D4 L _ Pay).
   rewrite (lin3w01_ties.len_of _ j 1) by (unfold thirdDate;lia). lia.
 - exact (lin3i49_form.slot_word d r j R D4 L Pay).
 - exact (lin3i49_form.slot_pair d r j R D4 L Pay).
 - exfalso. lia.
Qed.
End lin3w12_rowg.

Module lin3x04_spent.
Import lin3e20_zone lin3e35_kap lin3e38_sz lin3e42_fast lin3e227_upper lin3e288_reserve lin3e722_price lin3e723_intro lin3e724_tok lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Lemma toll_eleven P : RegA P -> tollL P<=11*4^Z.of_nat P.
Proof.
 intro R. pose proof (proj1 R) as L. pose proof (n_A _ L). pose proof (L_A _ L). unfold tollL. rewrite (UK_R P L). lia.
Qed.
End lin3x04_spent.

Module lin3xi2_spent.
(* The row guards after row two's extra visit at a date 0 mod 4.  Row two (date S x) with one bare gap in its slot; row three with its limit raised by one. *)
Import lin3e565_tail lin3e565_seed.
Lemma date40 y : y mod 4=0 -> 12<=y -> y=thirdDate (thirdLength y)+3.
Proof. intros E L. unfold thirdDate,thirdLength. pose proof (Nat.div_mod y 4 ltac:(lia)). pose proof (Nat.div_mod (y-9) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (y-9) 4 ltac:(lia)). lia. Qed.
End lin3xi2_spent.

Module lin3w11_size.
Import lin3e659_bound lin3e41_tow lin3e221_loop lin3e20_zone lin3e699_guard lin3e671_law lin3e223_place lin3e35_kap lin3e705_end lin3e137_cnt.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Opaque wideMarker rootDate upperP lastTurn.
(* For both origins the last turn is q or q+1 and the number
   of pairs differs by at most one. The turn term in the height
   cancels the four ordinary turns charged to each root visit. *)
Lemma visitsO o n i q C h :
 level n=i+6 -> let k:=level n in let F:=4^(4+i) in
 let u:=lin3h94_tail.turnsLeftO o (S n) h in
 lastTurn k<=q<=S (lastTurn k) -> rootDate k<=C<=rootDate k+i ->
 18+4*q<=h<=18+4*q+4 ->
 3*P0K k+11=368*F /\ 256*(i+1)<=F /\ q<=4*F /\
 F+4<=u /\ 2*F+2<=u+4*(q-C) /\ u+12*(q-C)+21<=3*F.
Proof.
 intros K k F u Q R H. assert (K6:6<=k) by lia.
 assert (Shift:cntA (S n) o<=cntA (S n) false<=cntA (S n) o+1)
   by (unfold cntA;destruct (Nat.even _),o;lia).
 pose proof (proj1 (proj2 (lin3e700_space.room_to_cross n K6))) as Room. fold k in Room.
 pose proof (proj2 (lin3h94_tail.turns_specO o (S n) h ltac:(lia))) as V. fold u in V.
 assert (1<=lin3h94_tail.leftCountO o (S n)<=2)
   by (unfold lin3h94_tail.leftCountO;destruct (Nat.even _);lia).
 pose proof (lin3v05_front.cnt_closed (S n)) as M.
 assert (N:S n=i+3) by (unfold level in K;lia).
 replace (S n+2) with (S (4+i)) in M by lia. rewrite Nat.pow_succ_r' in M. fold F in M.
 destruct (lin3v05_band.top_facts k i K) as (D & _ & _ & I & _). fold F in D,I.
 pose proof (lin3v06_dates.root_hi k K6) as RH. pose proof (lin3v06_dates.root_lo k ltac:(lia)) as RL.
 pose proof (lin3v06_dates.turn_hi k K6) as TH. unfold lin3e83_law.pK in RH,RL,TH.
 pose proof (lin3e699_bound.root_before_stop k K6).
 clearbody F u. repeat split;lia.
Qed.
(* At the turn itself the returning register has height H.
   Above twice the contact size it has at least a full root step
   P+4 = 4X to spare.
   Shifting to the final exit adds only the front and the short
   extension, both included in the interval for qe. *)
Definition available T P q C i qe :=
 i+(T+39)<=qe /\ qe+q+3<=6*T /\
 2*T+2<=qe+(q-C)*(P+3) /\
 qe+((S (S q)-C)*(P+3)+S C+3*P+12)<=5*T.
Definition budget X T P q C i u :=
 let H:=u*X+S (q-C)*(P+3) in
 (2*T+P+4<=H<=3*T) /\
 forall qe,u*X<=qe<=u*X+2*q+16*X+60 -> available T P q C i qe.
Lemma cost F X T P q C i u :
 256*(i+1)<=F -> 100*F<=X -> P+4=4*X -> F*(X-3)<=T -> T+3<=F*X ->
 C<=q -> q<=4*F -> F+4<=u -> 2*F+2<=u+4*(q-C) -> u+12*(q-C)+21<=3*F ->
 budget X T P q C i u.
Proof.
 intros Fi XF PX LT HT Cq Q U L H.
 pose proof (Nat.mul_le_mono_r _ _ X U).
 pose proof (Nat.mul_le_mono_r _ _ X L).
 pose proof (Nat.mul_le_mono_r _ _ X H).
 pose proof (Nat.mul_le_mono_r 256 F X ltac:(lia)).
 assert (E:(q-C)*(P+3)+(q-C)=4*((q-C)*X)) by (clear - PX;nia).
 pose proof (Nat.le_0_l ((q-C)*X)).
 rewrite Nat.mul_sub_distr_l in LT.
 unfold budget,available. cbv zeta. replace (S (S q)-C) with (S (S (q-C))) by lia.
 rewrite !Nat.mul_add_distr_r,<-!Nat.mul_assoc in *.
 split;[split;lia|intros qe B;repeat split;lia].
Qed.
Theorem window o n i q C h : level n=i+6 -> let k:=level n in
 lastTurn k<=q<=S (lastTurn k) -> rootDate k<=C<=rootDate k+i -> C<=q ->
 18+4*q<=h<=18+4*q+4 ->
 budget (PK k+3) (dP (profile k i)) (upperP k) q C i (lin3h94_tail.turnsLeftO o (S n) h).
Proof.
 intros K k Q R Cq H.
 destruct (visitsO o n i q C h K Q R H) as (D & F & Q4 & V & Lo & Hi).
 destruct (lin3v05_band.top_facts k i K) as (_ & _ & _ & _ & LT & HT & _).
 refine (cost _ _ _ _ _ _ _ _ F _ _ _ HT Cq Q4 V Lo Hi).
 - unfold PK,k. clear - D F. lia.
 - change (Pnx (PK k)+4=4*(PK k+3)). unfold Pnx. lia.
 - rewrite Nat.add_sub. exact LT.
Qed.
Lemma regular n i h : level n=i+6 -> let k:=level n in let q:=lastTurn k in
 18+4*q<=h<=18+4*q+4 ->
 budget (PK k+3) (dP (profile k i)) (upperP k) q (rootDate k) i (turnsLeft (S n) h).
Proof.
 intros K k q. exact (window false n i q (rootDate k) h K (conj (le_n _) (Nat.le_succ_diag_r _))
   (conj (le_n _) (Nat.le_add_r _ _)) (Nat.lt_le_incl _ _ (lin3e699_bound.root_before_stop k ltac:(lia)))).
Qed.
End lin3w11_size.

Module lin3ex4_pass.
Import lin3e659_bound lin3e257_measured lin3e221_loop lin3r_rules lin3b2_rle lin3e699_guard lin3e223_place lin3e35_kap lin3e705_end lin3e504_hist
 lin3e91_chain.
Local Notation FV := lin3f27_link.FV.
Local Opaque wideMarker upperP lastTurn.
Local Notation mP n := (lin3i08_pass.startMeter (S n)).
Local Notation mF n := (lin3e395_band.initial_width (S n)).
Lemma cap_pinch n0 i : let n:=S n0 in level n mod 4=2 -> lin3v14_face.capF n i (mP n).
Proof.
 intros n K4. refine (lin3i18_cap.start_cap_level (S n) (S i) _). apply lin3v05_step.odd_two.
 replace (n+4) with (level n) by (unfold level;lia). exact K4.
Qed.
Lemma cap_fold n0 i : let n:=S n0 in level n mod 4=3 -> lin3v14_face.capF n i (mF n).
Proof.
 intros n K4. refine (lin3i18_cap.width_cap_level (S n) (S i) _).
 apply Nat.even_spec. unfold n,level in K4. exists (2*((S (S (S n0))+2)/4)).
 pose proof (Nat.div_mod (S (S (S n0))+2) 4 ltac:(lia)) as D1. clear - K4 D1. unfold n. lia.
Qed.
End lin3ex4_pass.

Module lin3w36_row.
Import lin3e657_gap lin3e41_tow lin3e9_unit lin3e39_inst lin3e525_tick lin3e257_budget lin3e729_slots lin3e93_sweep lin3e20_zone lin3e570_row lin3e729_caller.
Local Notation gapAt := lin3e657_gap.gapAt.
Local Opaque rowPrice returnFields.
Definition crossOf d r x : lin3e257_budget.fields :=
 let '(n,G,_,b):=returnFields d r x in (S n,sixGap (dP d),Some (hold (dP d) G (rowPrice d r x)),b).
Local Transparent lin3e570_row.rowPrice.
Lemma cross_shape d r x b U :
 let P:=dP d in let y:=rowPrice d r x in (y<=AP P)%Z -> forall n G,
 lin3e766_turn.spareRear d y G (runsB P b U)=
 trailRuns [gapAt d r (S x) (x/2)] (lin3e729_slots.slotRuns P (S n,sixGap P,Some (hold P G y),b) U).
Proof.
 intros P y Cap n G. subst P y. unfold lin3e766_turn.spareRear. cbv zeta. rewrite (proj2 (Z.leb_le _ _) Cap).
 unfold lin3e766_place.crossedRear,lin3e766_place.crossed,lin3e729_slots.slotRuns,hold,lin3e288_reserve.hold. cbv zeta.
 cbn [runsZ]. rewrite (lin3v18_second.price_gap d r x). reflexivity.
Qed.
Local Opaque lin3e570_row.rowPrice.
End lin3w36_row.
