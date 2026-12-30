(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c5_to_f84_kind c5_to_xv5_slot d0_to_e18_cycle e101_to_i18_meter e112_to_e216_room e122_to_i44_rear
 e131_to_f79_base e134_to_i06_rear e137_to_e293_walk e209_to_zq_tail e20_to_xh4_ser e210_to_e690_price e21_to_e196_balance e221_to_e308_gate
 e225_to_e226_exit e227_to_e373_lift e235_to_x75_room e237_to_xx0_contact e270_to_e615_leaf e311_to_e525_entry e318_to_i23_rows e326_to_e326_convert
 e331_to_e709_stage e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow e415_to_e415_join e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen
 e478_to_f03_fits e488_to_e607_rise e494_to_h10_route e495_to_e498_short e556_to_i44_tape e573_to_e601_four e623_to_w03_size e702_to_xd9_head
 e702_to_xu6_ser e708_to_v21_tight e726_to_xu2_inst e74_to_e96_ind e768_to_ya5_kstop e774_to_e775_base e774_to_xu9_res e83_to_e105_model
 e84_to_e734_frozen e89_to_e701_range ex4_to_xp0_read exi_to_xx3_fit exv_to_zg_exit f01_to_f03_head f01_to_xw2_walk f10_to_f10_stage f80_to_xv9_deep
 h90_to_h90_root h95_to_xx3_read h96_to_xt6_three i38_to_x03_budget v06_to_x47_face xm9_to_xs8_wroute.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Notation siteR := lin3xs4_stop.siteR.

Module lin3v17_lsize.
Import lin3e41_tow lin3e221_loop lin3e20_zone lin3e223_place lin3e35_kap.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Opaque upperP.
Lemma top_is_row k z : k=z+7 ->
 dP (profile k (S z))=lin3i25_sizes.rowP (Pnx (upperP k)) (k-4).
Proof.
 intro K. replace (k-4) with (S (S (S z))) by lia.
 exact (lin3e588_cost.row_width k (S (S (S z)))).
Qed.
(* At the top row the remaining gap is the initial gap less one per row. *)
Lemma top_heights n z :
 let k:=level n in let T:=dP (profile k (S z)) in
 let e:=lin3e226_space.exitSize n in let C:=Pnx (lin3e223_place.upperP k) in
 k=z+7 ->
 4*lin3i25_sizes.farE e C (k-4)+22*P0K k+38=4*T+4*(z+3) /\
 4*lin3i25_sizes.farX e C (k-4)+22*P0K k+22=8*T+4*(z+3).
Proof.
 intros k T e C K.
 pose proof (lin3i25_sizes.exit_gap n) as Gap. pose proof (lin3i25_sizes.exit_ten n) as H.
 pose proof (top_is_row k z K) as Top. fold e C k in Gap,H. fold C T in Top.
 pose proof (lin3i25_sizes.farE_balance e C (k-4) ltac:(lia)).
 lia.
Qed.
(* In top prices the window runs from the entry plus five
   level prices and 26 to the exit less sixteen. *)
Definition handWin n z v : Prop :=
 let k:=level n in let T:=dP (profile k (S z)) in
 2*T+2*z+39<=2*v+P0K k /\ 2*v+11*P0K k+37<=4*T+2*z.
End lin3v17_lsize.

Module lin3v17_lopen.
(* A returning line needs only the kind and a height in this interval. *)
Import lin3e20_zone lin3e221_loop lin3e223_place lin3e93_sweep lin3i25_sizes lin3v17_lsize.
Local Open Scope nat_scope.
Definition lineMark (W:nat->Prop) k h y :=
 lin3f83_class.kinds8 k h /\ exists v,y=S v /\ W v.
Definition handFacts n z := lineMark (handWin n z).

(* A line has k-5 intervening rows, possibly none. The same inequalities
   ensure that it can pay, and bound every suffix of its last contact. *)
Definition lineTest n (Tail:nat->Prop) v :=
 let k:=level n in let C:=Pnx (upperP k) in let T:=rowP C (S (k-5)) in
 let f:=farX (lin3e226_space.exitSize n) C (k-4) in let e:=2+v+f in
 10<=v /\ v+16<=f<=2*v /\ 2*T+9<=e /\ e+5<=Pnx T /\
 forall p,Pnx T+e<=p<=Pnx T+e+2 -> Tail p.

Lemma hand_bounds n z v :
 let k:=level n in k=z+7 -> handWin n z v ->
 lineTest n (lin3f49_tail.tailRange k (S z)) v.
Proof.
 intros k K Win. unfold handWin in Win. cbv zeta in Win. fold k in Win.
 unfold lineTest. cbv zeta. fold k. replace (S (k-5)) with (k-4) by lia.
 rewrite <-(top_is_row k z K).
 destruct (lin3v05_band.top_facts k (S z) ltac:(lia)) as (_ & HT & Hz & _).
 pose proof (top_heights n z K) as HF. cbv zeta in HF,HT. fold k in HF.
 unfold Pnx in *. repeat split;try lia.
 all: unfold lin3f49_tail.tailRange,lin3f49_tail.tailWidth;cbv zeta;
   change (lin3zh0_arrive.parentP k (S (S z))) with (lin3e41_tow.dP (lin3e584_row.profile k (S z)));intros;lia.
Qed.
End lin3v17_lopen.

Module lin3v19_floor.
Import lin3e41_tow lin3e221_loop lin3e20_zone lin3e699_guard lin3e671_law lin3e223_place lin3e35_kap lin3e705_end lin3e137_cnt.
Local Open Scope nat_scope.
Local Opaque rootDate lastTurn.
Definition resOf n : nat :=
 lin3i25_sizes.farE (lin3e226_space.exitSize (S n)) (Pnx (lin3e223_place.upperP (level (S n)))) (level (S n)-4)+3.
Lemma res_band n : lin3i25_band.irrBand (S n) (resOf n).
Proof. unfold lin3i25_band.irrBand,resOf. apply le_n. Qed.
End lin3v19_floor.

Module lin3x32_frame.
(* The line starts with the actual ending and height of its child. *)
Import Individual62.
Definition lineEntry (n z:nat) (dst:Q*tape) : Prop :=
 lin3f85_top.endStateM (S n) (lin3v17_lopen.handFacts (S n) (S z))
   (lin3v19_floor.resOf n) dst.
End lin3x32_frame.

Module lin3ex1_levels.
(* Entries and the four kinds of step within a cycle. *)
Import lin3r_rules.
Local Open Scope nat_scope.
Local Notation lineEntry := lin3x32_frame.lineEntry.
Local Notation stepTo src P := (exists dst,src -[tm]->+ dst /\ P dst).
Definition entry (k:nat) (c:Q*tape) : Prop := lin3v05_end.entAt (k-4) (k-6) c.
Definition regular (k:nat) (c:Q*tape) : Prop := c0 -[tm]->+ c /\ entry k c.
Lemma shift8 k : 8<=k -> exists j,k=8+j. Proof. intro H. exists (k-8). lia. Qed.
(* The step at level k, by k mod 4.  0 (child): the level ends in the entry of a line level.  1 (line): given a run from a reachable child start to the line entry,
   both levels together take that child start to the next regular entry.  2 (pinch) and 3 (fold): from the regular entry to the regular entry of the next level. *)
Definition stepAt (k:nat) : Prop := match k mod 4 with
 | 0 => forall c,regular k c -> stepTo c (lineEntry (k-4) (k-7))
 | 1 => forall c d,c0 -[tm]->+ c -> c -[tm]->+ d -> lineEntry (k-5) (k-8) d -> stepTo c (regular (S k))
 | _ => forall c,regular k c -> stepTo c (regular (S k)) end.
End lin3ex1_levels.

Module lin3xe9_pass.
Import lin3e659_bound lin3e257_measured lin3e221_loop lin3r_rules lin3e699_guard lin3e671_law lin3e35_kap lin3e504_hist lin3e91_chain.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque wideMarker rootDate lastTurn.
(* The root row's facts at the date after the last turn, for every root class. *)
Theorem last_rows k : let C:=rootDate k in let q:=lastTurn k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let h:=wideMarker d r q in
 6<=k -> C<q ->
 lin3e664_solid.intact d r (S q) h /\ lin3e716_iter.canKeep d r (S q) h.
Proof.
 intros C q d r h K L. pose proof (lin3r_rules.le_4_6 _ K) as K4.
 pose proof (proj1 (lin3e669_origin.bottom_ready k K4)) as V.
 pose proof (lin3e669_align.marker_bound C) as M.
 pose proof (proj2 (lin3e716_seed.root_retain false k C (S C) (lin3e259_index.markerAt 2 C) K4
   (lin3e671_law.root_date k K4) (or_intror (conj eq_refl (conj (le_n _) (le_S _ _ M)))))
   (S (q-S C))) as Y.
 cbn [lin3e716_iter.savedCount] in Y. replace (S C+S (q-S C)) with (S q) in Y by lia. replace (S C+(q-S C)) with q in Y by lia. fold h in Y.
 exact (conj (proj1 (proj2 (lin3e664_prefix.usable d r q V))) Y).
Qed.
End lin3xe9_pass.

Module lin3xs8_stop.
(* The full fourth pair, with and without a saved first marker. *)
Import Individual62 lin3r_rules lin3b2_rle lin3e20_zone lin3e659_bound lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e91_chain lin3e699_guard
 lin3e700_space lin3e712_rest lin3e787_stop lin3e705_end lin3xs8_band lin3e41_tow lin3e570_row lin3e594_prefix lin3e664_solid lin3e672_lean
 lin3e716_rear lin3e716_turn lin3e525_plan lin3e669_origin lin3e695_base lin3e37_lean lin3e137_cnt lin3e96_ind lin3f01_trail.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque wideMarker lastTurn lin3e671_law.rootDate lin3f01_trail.tailAt.
Section Full.
Local Notation tailPairs := lin3e705_gate.tailPairs.
Local Notation tailWait := lin3e705_gate.tailWait.
Import lin3h05_origin lin3e227_relay.
Import lin3xt6_route lin3xt6_reg lin3xu5_route lin3e709_walk.
Local Notation uWide := lin3v16_mfour.uWide.
(* On a child, a pinch and a fold, the second visit keeps the same
   marker. The route only selects how to read the exposed register. *)
Theorem full_siteR n (RT:Route false n) rear c :
 let k:=level n in let q:=lastTurn k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 6<=k -> fullFour k q -> lin3xs4_stop.siteR n rear c ->
 fullEnd RT (tailPairs q) (tailWait q)
   (trailRuns (previousGaps k (S q)) (putRear d r (S q) (wideMarker d r q) rear)) c.
Proof.
 intros k q d r K W Site.
 destruct (lin3xe9_pass.last_rows k K (lin3e699_bound.root_before_stop k K))
   as (In & M & Fit & Force & Digit & Test).
 destruct (bottom_ready k (lin3r_rules.le_4_6 _ K)) as [V Rap].
 pose proof (root_lined k (lin3r_rules.le_4_6 _ K)) as L.
 pose proof (turn_kept d r (S q) _ rear V Rap L Test In M Fit Force Digit) as Act.
 cbv zeta in Act. unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
 destruct (room_to_cross n K) as (FD & Space & FitP).
 destruct (lin3e787_site.ordinary_date q) as (Idx & D).
 pose proof (chooses_full k K W) as Lift. fold q in Lift. rewrite <-Idx,<-D in Lift.
 pose proof (full_pass false n RT q (trailRuns (previousGaps k q) rear) _ c FD Space FitP Lift Site Act) as Ended.
 assert (Hp:S (S (S (S (pairsO false q))))=tailPairs q)
   by (unfold tailPairs,pairsO;cbn [lin3e368_origin.origin];lia).
 rewrite Hp,D in Ended. exact Ended.
Qed.

Variable n:nat.
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Hypothesis K : 6<=k.
Import lin3xs4_stop.
Lemma short_visit : (forall RT,shortPass n RT) -> finalVisit n q.
Proof.
 intro Visit. pose proof (lin3w23_marker.last_marker k K) as Mk.
 split;[lia|]. split.
 { exact (lin3xf5_scan.visible_fee _ _ q (proj2 (bottom_ready k ltac:(lia))) Mk). }
 intro RT. destruct (Visit RT) as (fr & e & Q & E & Out & Run).
 exists fr,e,Q. split;[exact E|]. split;[lia|]. split;[auto|]. split;[exact Out|].
 intros u m B src U Site. exact (Run _ src Site).
Qed.
(* Crossing the fourth pair is exactly a visit at the next date,
   with no extra cell. The saved marker is part of the new rear. *)
Lemma full_visit : fullFour k q -> finalVisit n (S q).
Proof.
 intro W. split;[lia|]. split.
 { apply (lin3w23_marker.fee_cap false k _ ltac:(lia)). change (lin3h68_root.seedFactor false) with 1%Z.
   destruct W as [W1 _]. cbn [cpFactor] in W1. clear - W1. lia. }
 intro RT. set (side:=lastSide (rt_f RT) (uWide n)).
 exists (lin3i39_rows.entryFront side),0,(lin3xs8_wroute.wideP RT (uWide n) (tailWait q)).
 split;[lia|]. split;[lia|]. split;[destruct side;discriminate|]. split.
 - rewrite ordinary_width,Nat.add_0_r.
   replace (3+2*(S q+2)) with (tailWait q) by (unfold tailWait;lia).
   exact (wide_front RT (uWide n) (tailWait q)).
 - intros u m B c U Site. rewrite <- (lin3i47_put.put_rear d r u m q B U).
   exact (full_siteR n RT _ c K W Site).
Qed.
End Full.
End lin3xs8_stop.

Module lin3ya0_free.
(* The entry of a level as the level theorems use it: entryF n0 z src says that src is the start of level n0+5 = z+7 with a sound left word. *)
Import lin3r_rules.
Local Open Scope nat_scope.
Definition entryF := lin3v05_end.entW.
End lin3ya0_free.

Module lin3ya1_cond.
(* Child and line steps between regular entries. *)
Import lin3r_rules lin3ex1_levels lin3ya0_free.
Local Open Scope nat_scope.
Definition kidStep (n0 z:nat) : Prop := forall src:Q*tape,c0 -[tm]->+ src -> entryF n0 z src -> exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Theorem kid_stepAt k : 8<=k -> k mod 4=0 -> kidStep (k-5) (k-7) -> stepAt k.
Proof. intros K M H. destruct (shift8 k K) as (j & E). subst k. unfold stepAt. rewrite M. intros c (Start & En). exact (H c Start En). Qed.
End lin3ya1_cond.
