From L3 Require lin3e35_kap lin3e36_res lin3e37_lean lin3e134_tok lin3e221_blocks lin3e224_class lin3e227_relay lin3e308_gate lin3e308_test lin3e368_origin lin3e395_band lin3e707_token lin3e709_walk lin3e787_stop lin3f27_link lin3h05_origin lin3h94_tail lin3h96_series lin3i03_meter lin3v20_room lin3v20_tail4 lin3x03_tape lin3xs6_z_x07_site lin3xs6_z_x07_four lin3xs6_z_x03_tape lin3xs6_rel lin3x07_short lin3xj2_pass lin3ya3_z_xs4_line lin3ya7_exit.
From L3 Require lin3xt6_route lin3xv3_route lin3xv3_cross lin3xu9_two lin3f01_enter lin3ya9_site lin3e36_resK.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e83_law lin3e221_loop lin3e137_cnt lin3h92_meter lin3h05_origin.
(* lin3ya9_lpass (stage lin3ya9, by hand): THE LINE'S STOP CROSSFOUR IN THE CASCADE BAND, 19208/4091 <= R <= 5, R = 2^pK k / (266864896 y), y = measuredL k (lastTurnL k).
   line_four_dropF : the pass itself (passF of the new base), front FV, turned to FE by the first saved marker; line_four_drop : the same as LinePass, the size at most one above qeShort.
   The reading is lin3xv3_route.older_route at route_even true, taken to the base without level cap by lin3xs6_rel.marginF_low (the reserve is 9).  No test, no level cap, no number width. *)
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Definition fourDropL (k:nat) : Prop := let w:=(266864896*measuredL k (lastTurnL k))%Z in (19208*w<=4091*2^pK k /\ 2^pK k<=5*w)%Z.
Section Line.
Variable n:nat.
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (countO true QL)))).
Local Notation hh := (S (S (S (S kk)))).
Local Notation tt := (S (S dd)).
Local Notation u4 := (lin3h94_tail.turnsLeftO true (S n) hh).
Hypothesis K9 : 9<=ka.
Hypothesis Irr : ka mod 4=1.
Hypothesis FD : first_dateO true ka<=QL.
(* the meter at the index six on *)
Lemma line_six : Yq ka (jj+6) (2+tt)=(266864896*measuredL ka QL)%Z.
Proof.
 replace jj with (17+8*(QL+2)) by (unfold lin3e227_relay.nextEight,indexO;cbn [lin3e368_origin.origin];clear;lia).
 replace dd with (2+2*(QL+2)) by (unfold lin3e227_relay.twoExtra,countO;cbn [lin3e368_origin.origin];clear;lia).
 set (j:=17+8*(QL+2)). set (d:=2+2*(QL+2)). assert (K:3<=ka) by (clear - K9;lia).
 assert (U:Yq ka j (2+d)=measuredL ka QL) by exact (meter_formulaL ka (QL+2)).
 assert (E:j=4*d+9 /\ 6<=d) by (unfold j,d;clear;lia). clearbody j d.
 pose proof (lin3e134_tok.Yq_j1 ka K j (2+d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B0.
 pose proof (lin3e134_tok.Yq_j1 ka K j (S (2+d)) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B1.
 replace (j+6) with (j+2+2+2) by lia. replace (2+S (S d)) with (S (S (2+d))) by lia.
 rewrite !(lin3e134_tok.Yq_i2 ka K) by (unfold lin3e134_tok.expZ;lia). lia.
Qed.
Lemma line_prepared : first_dateO true ka<=QL /\ 2*pairsO true (S QL)<=cntA (S n) true /\ 2*kk+12<=cntA (S n) true /\ lin3e36_resK.fitsK ka (lin3e368_origin.pairBase ka true kk+10).
Proof. destruct (lin3v20_room.stop_room n Irr K9) as (_ & _ & A & B & C & _). exact (conj FD (conj A (conj B C))). Qed.
Lemma turns_two : lin3h94_tail.turnsLeftO true (S n) (S (S kk))=S (S u4).
Proof.
 destruct (lin3v20_room.stop_room n Irr K9) as (_ & Lc & _ & B & _).
 destruct (lin3h94_tail.turns_specO true (S n) (S (S kk)) ltac:(clear - B;lia)) as (_ & E1).
 destruct (lin3h94_tail.turns_specO true (S n) hh ltac:(clear - B;lia)) as (_ & E2). rewrite Lc in E1,E2. clear - E1 E2. lia.
Qed.
(* the size *)
Lemma drop_size Ev Lc : lin3xv3_route.olderW (lin3xt6_route.route_even true n Ev Lc) u4 tt=S (lin3x07_short.qeShort n)+(if lin3e709_walk.lastSide false u4 then 0 else 1).
Proof.
 unfold lin3xv3_route.olderW,lin3x07_short.qeShort,lin3xt6_route.route_even. cbn [lin3xt6_route.rt_w lin3xt6_route.rt_f]. unfold lin3h94_tail.tailSeedO. rewrite Ev,Lc,turns_two.
 generalize (if lin3e709_walk.lastSide false u4 then 0 else 1). generalize u4 dd (PK ka). clear. intros u d p s. cbn [Nat.mul Nat.add]. generalize (u*(p+3)). intro y. lia.
Qed.
Hypothesis Test : lin3e787_stop.stopSpec ka jj dd lin3e787_stop.CrossFour.
Hypothesis Band : fourDropL ka.
Theorem line_four_dropF : lin3xs6_z_x07_site.passF n (wid n) lin3f27_link.FV (lin3x07_short.qeShort n+(if lin3e709_walk.lastSide false u4 then 0 else 1)).
Proof.
 intros FbN Rr c Bs. assert (K:7<=ka) by (clear - K9;lia). destruct Band as (B1 & B2). cbv zeta in B1,B2. rewrite <-line_six in B1,B2.
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & _ & Room2 & _).
 destruct (lin3ya9_site.four_dropsO true n FbN QL Rr c K line_prepared Test B1 B2 Bs)
  as (vs & g & p & rest & Rt & cr & mid & Run & Rear & RP & RN & A4 & X & N & Ei & Ex & Cap & At).
 rewrite <-Ei in B2.
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 destruct (lin3xv3_cross.cross_series true n hh tt (lin3e37_lean.L6K ka) A4 X N ltac:(unfold lin3e227_relay.twoExtra;clear;lia) Ex ltac:(clear - B2 Pos;lia) Cap (N.le_refl _)) as (Ser & _ & _).
 cbv zeta in Ser.
 pose proof (lin3h96_series.count_smallO true n) as Cs. pose proof (lin3xs6_z_x07_four.turns_four n Irr K9) as U4.
 assert (Sm:2*tt+2*u4<=cntA (S n) true+2).
 { destruct (lin3h94_tail.turns_specO true (S n) hh N) as (_ & L). clear - L X A4 Room2. unfold lin3h94_tail.trailIndexO,lin3e368_origin.pairBase,lin3e227_relay.twoExtra,pairsO,countO,lin3e368_origin.firstIndex in *. cbn [lin3e368_origin.origin] in *. lia. }
 pose proof (lin3xv3_route.older_route true n (lin3xt6_route.route_even true n Ev Lc) FbN hh _ tt (lin3e37_lean.L6K ka) vs g p rest cr Rt Rr eq_refl A4 X N) as T.
 cbv zeta in T. specialize (T Ser ltac:(clear - Sm Cs U4;lia) ltac:(clear - Sm Cs U4;lia) (lin3xu9_two.lean_broad ka K) Rear RP RN).
 destruct (T mid At) as (dst & Run2 & Md).
 exists dst,3. split;[exact (progress_trans _ _ _ _ Run Run2)|]. split;[left;reflexivity|].
 unfold lin3xs6_z_x03_tape.enteredF. refine (lin3i03_meter.met_weaken _ _ _ _ _ _ _ Md). intros e He.
 unfold lin3xv3_route.olderP in He. rewrite (drop_size Ev Lc) in He. apply (proj2 (lin3xs6_rel.marginF_low 9 _ _ _ _ _ e ltac:(lia))).
 replace (lin3x07_short.qeShort n+(if lin3e709_walk.lastSide false u4 then 0 else 1)+lin3x03_tape.slack lin3f27_link.FV) with (S (lin3x07_short.qeShort n)+(if lin3e709_walk.lastSide false u4 then 0 else 1)) by (cbn [lin3x03_tape.slack];clear;lia).
 exact He.
Qed.
Theorem line_four_drop : lin3ya3_z_xs4_line.LinePass n.
Proof.
 do 2 eexists. split;[exact line_four_dropF|]. destruct (lin3e709_walk.lastSide false u4);clear;lia.
Qed.
End Line.
(* the stop's test follows from the band; the exit in the root-free form of lin3ya7_exit *)
Theorem band_spec n : 9<=level n -> first_dateO true (level n)<=lastTurnL (level n) -> (0<measuredL (level n) (lastTurnL (level n)))%Z -> fourDropL (level n) ->
 lin3e787_stop.stopSpec (level n) (lin3e227_relay.nextEight (indexO true (lastTurnL (level n))+8)) (lin3e227_relay.twoExtra (S (S (countO true (lastTurnL (level n)))))) lin3e787_stop.CrossFour.
Proof.
 intros K9 FD P (B1 & B2). refine (lin3xj2_pass.four_spec n ltac:(clear - K9;lia) FD P _ _);revert P B1 B2;generalize (measuredL (level n) (lastTurnL (level n))) (2^pK (level n))%Z;clear;intros;lia.
Qed.
Theorem line_four_drop_exit n : 9<=level n -> level n mod 4=1 -> first_dateO true (level n)<=lastTurnL (level n) -> (0<measuredL (level n) (lastTurnL (level n)))%Z -> fourDropL (level n) ->
 exists qe,lin3ya7_exit.lineExit n (S (lastTurnL (level n))) lin3f27_link.FE qe /\ lin3x07_short.qeShort n<=qe<=S (lin3x07_short.qeShort n).
Proof.
 intros K9 Irr FD P B. eexists. split;[exact (lin3ya7_exit.exit_pass n ltac:(clear - K9;lia) lin3f27_link.FV _ (line_four_dropF n K9 Irr FD (band_spec n K9 FD P B) B))|].
 match goal with |- context [if ?b then _ else _] => destruct b end;clear;lia.
Qed.
