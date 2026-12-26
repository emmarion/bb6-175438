(* lin3xy4_rows (stage lin3xy4): THE STATES THAT PLUG INTO lin3xy4_state.AnyF.
     any_law  : a row law of lin3xx7_law (no carry);
     any_wide : a row at a date 0 mod 4 with 15 A <= 352 X (lin3xy4_gate.wideRow): it carries; body = the one-gap slot (lin3xu0_walk.bareSlot) over the raised rows above; the gap is read by lin3xy4_read.gap_read from the bound of lin3xv7_slot.edge_token.
   Level a variable, no cap, no width, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xy4_state lin3xy4_gate lin3xy4_raise lin3xy4_read lin3xy4_walk lin3xy4_law lin3xx7_law lin3xv7_slot lin3xv6_link lin3xv6_kind lin3ya8_z_xu0_walk lin3xu0_walk lin3xu0_state lin3xu0_row lin3xy0_row lin3e786_rear lin3e671_law lin3xw7_ready lin3xs6_z_i49_form lin3xs6_z_f10_guard lin3h97_scan lin3v13_scan lin3exv_dates lin3exv_edge lin3i12_fee lin3e725_tag lin3f34_rows lin3e768_pass lin3e271_full lin3e570_slots lin3e565_seed lin3e565_tail lin3e729_slots lin3xd7_spent lin3e772_index lin3xw3_low lin3f27_fold lin3e722_price lin3e257_div lin3e716_iter lin3e716_turn lin3xy0_row lin3f27_link lin3e93_sweep lin3e573_order lin3e9_unit lin3xv6_link.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3e227_upper lin3e570_row lin3xu0_state lin3xv6_link lin3xy4_state.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation AP := lin3e9_unit.AP.
Local Notation afterPasses := lin3e766_roll.afterPasses.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Opaque lin3e570_row.rowPrice lin3e570_slots.feeAt tollL rootDate lin3e729_caller.returnFields lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e766_roll.afterPasses.
Lemma rear_any n0 T : let k:=level (S n0) in 7<=k -> rU k 0<rM k 0 -> (rowPrice (rD k 0) (rR k 0) (rU k 0)<tollL (dP (rD k 0)))%Z ->
 lin3e716_fields.secondRear k (rootDate k) (afterPasses (rD k 0) (rR k 0) (S (rU k 0)) (rU k 0/2) (rM k 0) T).
Proof. intros k K Lt Tl. exact (lin3e786_rear.low_rear k (rootDate k) _ K (lin3e671_law.root_date k K) Tl). Qed.
Theorem any_law n0 j Sl f : let k:=level (S n0) in 7<=k -> j+4<=k -> lin3xx7_law.LawF k j Sl f -> (rU k j mod 4=3 -> f=F1) ->
 AnyF k j false (fun b T=>lin3xx7_law.lawRow k j (lim k j b) Sl T) (fun _=>f).
Proof.
 intros k K J (Jm & U13 & Tl & Vis & Wk) E3. assert (Um:rU k j<rM k j) by exact (Nat.lt_trans _ _ _ (Nat.lt_succ_diag_r _) Jm). split;[exact Um|]. split;[exact U13|]. split.
 { intros A R U z c0 Fl Wv Ch St Rt. cbn [Child] in Ch. subst U. exact (Vis A R z c0 Fl Wv St Rt). }
 split;[intro T;exact (lin3xy4_raise.raise_tail k j K J Um (Sl T) Tl)|]. split;[exact Wk|]. split;[discriminate|].
 split;[|intros M _ _;exact (E3 M)]. intros E T. subst j. exact (rear_any n0 _ K Um Tl).
Qed.
Section Wide.
Variables n0 j:nat.
Local Notation k := (level (S n0)).
Hypothesis K : 7<=k.
Hypothesis J : j+5<=k.
Hypothesis W : lin3xy4_gate.wideRow k j.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Local Notation x := (rowPrice (rD k j) (rR k j) (rU k j)).
Local Notation gap := (lin3e768_pass.backGap P x (lin3e570_slots.feeAt d r (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)))).
Lemma wide_raises : S j+4<=k -> raisedOK k (S j).
Proof.
 intro Jk. pose proof W as (O & M4 & _). pose proof (lin3xw3_low.date_floor k (k-7) j ltac:(lia) ltac:(lia)) as F49. destruct O as (_ & _ & X12 & _). unfold raisedOK. cbv zeta.
 pose proof (lin3xu0_row.row_is k j K ltac:(lia)) as R. pose proof (lin3xu0_row.row_is k (S j) K Jk) as R'.
 pose proof (lin3exv_dates.extra_row k j _ _ _ _ (rU k j) K R R' M4 X12) as Lk. change (lin3e565_tail.thirdLength (rU k j)) with (rM k (S j)) in Lk.
 refine (lin3exv_edge.extra_total k (S j) _ _ _ _ K R' _ Lk _).
 - cbn [lin3xu0_row.rM]. unfold lin3e565_tail.thirdLength. apply (Nat.div_le_lower_bound (rU k j-9) 4 2);lia.
 - pose proof W as (_ & _ & Ch). unfold lin3e772_index.chargeAt in Ch. rewrite <-(lin3xu0_row.row_size k j K ltac:(lia)). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)). lia.
Qed.
Definition wideBody (b:bool) (T:list run) : list run := lin3f27_fold.rowsRuns [rowV k j b Carry] T.
Lemma wide_body b T : wideBody b T=afterPasses d r (S u) (u/2) (lim k j b) (trailRuns [gap] T).
Proof.
 pose proof (lin3xd7_spent.half_evenS u (proj1 (proj1 W))) as Hf. unfold wideBody. cbn [lin3f27_fold.rowsRuns rowV]. unfold lin3xu0_walk.bareSlot,lin3f34_rows.extraFields,lin3f27_link.rowRuns. rewrite Hf. reflexivity.
Qed.
Lemma wide_read f0 mg : f0=FE -> lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> lin3xx7_law.slotRead P mg f0 (trailRuns [gap]).
Proof.
 intros -> R0 R1. pose proof W as (_ & M4 & Ch). pose proof (lin3xy4_gate.positive1 (S n0) j K J) as Po. pose proof (lin3xu0_row.row_reg k j K ltac:(lia)) as Rg. pose proof (proj1 (proj1 Rg)) as Big. pose proof (lin3xy4_law.floor_of k j K J) as U49.
 destruct (lin3xu0_row.row_plain k j K ltac:(lia)) as (V & D4 & _). pose proof (lin3xu0_row.row_plain k j K ltac:(lia)) as Pl.
 assert (Ym:(x mod 4=3)%Z) by exact (lin3e725_tag.plain_digit d r u (u/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia)).
 pose proof (lin3xy4_gate.phase0 (S n0) j W) as Ph. set (t:=lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)) in *.
 assert (Pay:forall i,1<=i<u -> lin3e722_price.earlyPrice P (rowPrice d r i)) by (intros i I;exact (lin3i12_fee.basic_early _ _ _ _ _ i (lin3xu0_row.row_basic k j K ltac:(lia)) I)).
 pose proof (lin3xv7_slot.edge_token P _ _ x Rg D4 (Pay (S t) ltac:(lia)) (Pay (S (S t)) ltac:(lia)) Po Ym Ch) as Tk. cbv zeta in Tk. destruct Tk as (Gb & Gm).
 exists 1. split;[lia|]. split;[lia|]. intros y s Y Lim H.
 change (p4 P<=lin3e257_div.token P x (lin3e570_slots.feeAt d r t)-2<=64*p4 (Pnx P))%Z in Gb. change ((lin3e257_div.token P x (lin3e570_slots.feeAt d r t)-2) mod 4=3)%Z in Gm.
 pose proof (lin3f27_link.p4_nonneg P) as Q0.
 assert (Gz:Z.of_N gap=(lin3e257_div.token P x (lin3e570_slots.feeAt d r t)-2)%Z) by (unfold lin3e768_pass.backGap;fold t;lia).
 assert (Gr:lin3e105_skel.rN gap=3) by (unfold lin3e105_skel.rN;rewrite <-Gz in Gm;change 4%Z with (Z.of_N 4) in Gm;rewrite <-N2Z.inj_mod in Gm;lia).
 exact (lin3xy4_read.gap_read mg P gap y s R0 R1 ltac:(lia) Gr ltac:(rewrite Gz;exact Gb) Y Lim H).
Qed.
Lemma even_lim b : (b=true -> (valueAt d r m 0<=AP P)%Z) -> lin3xu0_walk.evenRow d r u (lim k j b).
Proof.
 intro Sv. pose proof W as ((Ev & Jm & U12 & Cap & Tl & Toll & H0 & Last) & _). split;[exact Ev|]. split;[unfold lim;destruct b;lia|]. split;[exact U12|]. split;[exact Cap|]. split;[exact Tl|]. split;[exact Toll|]. split;[exact H0|].
 exact (lim_pos k j b K ltac:(lia) ltac:(lia) Last Sv).
Qed.
Lemma wide_guards b : (b=true -> (valueAt d r m 0<=AP P)%Z) -> lin3h97_row.rowOK d r (S u) /\ lin3v13_scan.guardsV d r (S u) (u/2) (lim k j b-S u).
Proof.
 intro Sv. pose proof (even_lim b Sv) as Er. pose proof (lin3xy4_gate.early1 (S n0) j W) as Jm.
 destruct (lin3ya8_z_xu0_walk.even_form k j (lim k j b) K ltac:(lia) ltac:(lia) Er (lin3xy4_law.clear_of k j K J (S u) ltac:(lia))) as (Ok & Gd & _).
 rewrite (lin3xd7_spent.half_evenS u (proj1 Er)) in Gd. exact (conj Ok (lin3v13_scan.guards_V _ _ _ _ _ Gd)).
Qed.
Theorem any_wide : AnyF k j true wideBody (fun _=>FE).
Proof.
 pose proof (lin3xy4_gate.early1 (S n0) j W) as Jm. pose proof (lin3xy4_law.floor_of k j K J) as U49. pose proof W as ((Ev & _ & _ & _ & Tl & _ & _ & Last) & M4 & _).
 pose proof (proj1 (proj1 (lin3xu0_row.row_reg k j K ltac:(lia)))) as Big. pose proof (lin3xu0_row.row_plain k j K ltac:(lia)) as Pl.
 destruct (lin3xv6_link.rok j) as (R0 & R1).
 split;[lia|]. split;[lia|]. split;[intros A R U z c0 Fl Wv Ch St Rt;exact (lin3xy4_gate.visit_wide (S n0) j K J W A R U z c0 Fl Wv Ch St Rt)|].
 split;[intro T;rewrite !wide_body;exact (lin3xy4_raise.raise_tail k j K ltac:(lia) ltac:(lia) (trailRuns [gap] T) Tl)|]. split.
 { intros b fr lo hi Rs Lo Hi q s Q St.
   assert (Sm:(b=true -> (valueAt d r m 0<=AP P)%Z) -> lin3ya8_z_xv4_link.walkB (10+Z.of_nat j)%Z P (fr,3) (FE,3) lo hi (lin3f27_link.rowGrow d r u (lim k j b)) 1 (fun T=>afterPasses d r (S u) (u/2) (lim k j b) (trailRuns [gap] T))).
   { intro Sv. destruct (wide_guards b Sv) as (Ok & Gd). pose proof (even_lim b Sv) as (_ & Jl & _ & _ & _ & _ & _ & La).
     exact (lin3xy4_walk.saved_gen d r u (lim k j b) Big Pl Ok Jl La Gd (trailRuns [gap]) FE _ fr lo hi (wide_read FE _ eq_refl R0 R1) R0 R1 Lo Hi). }
   assert (Al:lin3ya8_z_xv4_link.walkB (10+Z.of_nat j)%Z P (fr,3) (FE,3) lo hi (lin3f27_link.rowGrow d r u (lim k j b)) 1 (fun T=>afterPasses d r (S u) (u/2) (lim k j b) (trailRuns [gap] T))).
   { destruct b;[|exact (Sm ltac:(discriminate))]. destruct (Rs eq_refl) as ([Sv|Sp] & Nf);[exact (Sm (fun _=>Sv))|].
     destruct (wide_guards false ltac:(discriminate)) as (_ & Gd). destruct (lin3xu0_row.row_ready k j K ltac:(lia) ltac:(lia)) as (_ & _ & Rp & _ & Li & _).
     exact (lin3xx7_law.gone_gen d r u m Big Pl Rp Li ltac:(lia) Jm (lin3xy4_law.clear_of k j K J (S u) ltac:(lia)) Gd Sp (lin3xy0_row.two_before k j K ltac:(lia) ltac:(lia) Sp)
       (lin3xy4_law.digit_last k j K J Ev Jm ltac:(lia)) (lin3xy0_row.toll_pos k j K ltac:(lia)) (trailRuns [gap]) FE _ fr lo hi (wide_read FE _ eq_refl R0 R1) R0 R1 Nf Lo Hi). }
   destruct (Al q s Q St) as (o & l & e & q' & S1 & S2 & S4 & S5 & S3). exists o,l,e,q'. split;[exact S1|]. split;[exact S2|]. split;[exact S4|]. split;[exact S5|]. intro T. rewrite wide_body. exact (S3 T). }
 split;[intros _;split;[exact (wide_raises ltac:(lia))|intros _;discriminate]|].
 split;[|intros M3 f _;lia]. intros E T. rewrite wide_body. generalize (trailRuns [gap] T). intro T'. clear -K E Jm Tl. subst j. exact (rear_any n0 T' K ltac:(lia) Tl).
Qed.
End Wide.
