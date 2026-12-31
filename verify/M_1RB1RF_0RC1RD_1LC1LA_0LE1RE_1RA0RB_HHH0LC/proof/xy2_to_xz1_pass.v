(* 4 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import h95_to_xx3_read exv_to_exv_law b2_to_s3_walk d0_to_e18_cycle e237_to_xx0_contact e221_to_e308_gate e235_to_x75_room
 e237_to_xx0_contact e270_to_e615_leaf e311_to_e525_entry e318_to_i23_rows e38_to_e239_charge e39_to_w48_pow e415_to_e415_join e445_to_i49_final
 e556_to_i44_tape e573_to_e601_four e595_to_e595_mass e623_to_w03_size e702_to_xd9_head e724_to_xv5_poly e726_to_xu2_inst e764_to_ya6_gone
 e768_to_ya5_kstop e772_bounds_to_bounds e774_to_e775_base e774_to_xu9_res e9_to_e16_pi ex4_to_xp0_read exi_to_xx3_fit exv_to_exv_dates
 exv_to_zg_exit f57_to_xw7_clock f80_to_xv9_deep h42_to_xg2_three xb1_to_xy3_scan xe2_to_xy4_adic xx3_to_yb1_mslot xy4_to_xz6_num.
From L3 Require lin3e93_sweep lin3r_rules lin3xy2_tape lin3xy4_cell.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3zg_free.
(* An unpaid row: at the date u, before its deadline, its price y is above its
   ceiling and below its toll. It makes one more turn and leaves a new slot.
   Let X=4^P and A the charge of y. The turn depends on y and u alone:
     y>=8.67 X, or y>AP, u odd    the head drops below the last marker (lean_visit)
     y<8.67 X, u even, 15 A>352 X the word falls down a strip, or below them all
     y<=AP, u odd                 the turn goes back over the old slot
     15 A<=352 X, u=2 mod 4       the turn sells the gap of the slot
     15 A<=352 X, u=0 mod 4       cannot be: the row calls and stops one date later (lin3e653_start).
   With y<=AP at an odd date, or 15 A<=352 X at u=2 mod 4, the new slot is
   the one that a paid row has one date later (quiet_slot).
   Every case ends in `placed`: the slot, the turn that made it, and its
   reading by either register. *)
Import lin3e41_tow lin3e227_upper lin3e570_row lin3e565_seed lin3e565_tail lin3xy2_tape lin3e729_caller lin3e653_start.
Local Notation AP := lin3e9_unit.AP.
Local Notation FV := lin3f27_link.FV.
Local Notation chargeAt := lin3e772_index.chargeAt.
Record freeRow d r (u f:nat) : Prop := {
 k_reg : lin3e42_fast.RegA (dP d); k_plain : lin3e725_tag.plainRow d r;
 k_ready : lin3e729_row.readyRow d r u; k_date : 13<=u;
 k_fund : forall a,1<=a<u -> rowFund d r a; k_clear : lin3f56_lean.clearOK d r (S u);
 k_money : (dM d<rowPrice d r u)%Z; k_low : (rowPrice d r u<tollL (dP d))%Z;
 k_call : u mod 4=0 -> ~callable d (rowPrice d r u);
 k_wind : lin3xu2_seed.apart (dP d) (dh d) (rowPrice d r u);
 k_floor : dh d<f; k_adic : lin3xz3_num.adicAt (dP d) f (rowPrice d r u);
 k_fee : lin3xy4_cell.clearFee (dP d) (rowPrice d r u) (rowPrice d r (u-2)) (rowPrice d r (u-1)) }.
(* A paid row keeps its slot. An unpaid row uses exactly one turn to
   install a new slot. *)
Definition placement d r u a S0 :=
 (a=u /\ S0=lin3e729_slots.slotRuns (dP d) (returnFields d r u)) \/
 (a=S u /\ forall T,turnsOn d r u (returnFields d r u) T (S0 T)).
Definition placed d r u := exists a S0 F,placement d r u a S0 /\ lin3xy0_link.slotLaw d r u a S0 F.
Section Row.
Variables (d:ldat) (r:Z) (u fb:nat).
Hypothesis H : freeRow d r u fb.
Local Notation P := (dP d).
Local Notation y := (rowPrice d r u).
Local Notation X := (4^Z.of_nat (dP d))%Z.
Local Notation h := (thirdLength u).
Let RA := k_reg _ _ _ _ H.
Let Pl := k_plain _ _ _ _ H.
Let Rd := k_ready _ _ _ _ H.
Let U13 := k_date _ _ _ _ H.
Let Tl := k_low _ _ _ _ H.
Let V := proj1 Pl.
Let D4 := proj1 (proj2 Pl).
Let Big : N.to_nat 976<=P := proj1 (proj1 RA).
Let Du := lin3e729_row.lands _ _ _ Rd.
Let Y0 := lin3e729_row.price_nonneg d r u V.
Let Early := fun a=>lin3i12_fee.basic_early d r u a Pl (k_fund _ _ _ _ H).
Lemma rate : (2<=dlam d)%Z. Proof. pose proof Rd as (L & _). lia. Qed.
Lemma last_digit : (y mod 4=3)%Z.
Proof. exact (lin3e725_tag.plain_digit d r u (u/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia)). Qed.
Lemma unpaid_marker : lin3e659_bound.wideMarker d r u=u/2.
Proof. pose proof Rd as (_ & Rp & _). exact (lin3xw4_visit.mark_half d r u V Rp Tl). Qed.
(* A new slot consumes its first turn. From the next date on it obeys
   the same law as the slot of a paid row. *)
Theorem given v S0 F : returnFields d r u=v -> (forall T,turnsOn d r u v T (S0 T)) ->
 lin3ya4_miss1.visitRead P S0 F -> placed d r u.
Proof.
 intros <- Turn Read. exists (S u),S0,F. split;[right;exact (conj eq_refl Turn)|].
 pose proof (lin3e725_tag.emitted_tags d r u Pl) as Fit. rewrite unpaid_marker in Fit. pose proof Rd as (Rate & Rp & Li & Mk).
 split;[lia|]. split;[exact Fit|]. split.
 { exact (conj Pl (conj Rp (conj Li (conj (k_clear _ _ _ _ H)
     (lin3e766_growth.restart_visits d r u V Rate Rp Du Mk (k_money _ _ _ _ H)))))). }
 unfold lin3xy0_link.slotRise. replace (S u-u) with 1 by lia.
 refine (lin3ya4_miss1.both_more _ _ _ _ _ _ _ _ _ Read _ _ _);lia.
Qed.
(* ---- the old slot *)
Lemma slot_good : lin3ya4_miss1.slotOK P (returnFields d r u).
Proof.
 pose proof (third_tail u ltac:(lia)) as T.
 exact (lin3w12_rowg.slot_any d r h RA D4 rate (u-thirdDate h) u ltac:(lia) ltac:(lia) Early).
Qed.
Lemma slot_phase : lin3e257_budget.phaseR (returnFields d r u)=u-thirdDate h /\ u-thirdDate h<=3.
Proof. split;[exact (lin3i09_fee.phase_at d r u ltac:(lia))|]. pose proof (third_tail u ltac:(lia)). lia. Qed.
(* The slot holds a fee at the even dates only. *)
Lemma fee_even G a b : returnFields d r u=(G,a,b) -> a<>None -> u mod 2=0.
Proof.
 intros E N. pose proof slot_phase as (S & _). rewrite E in S. pose proof (Nat.div_mod_eq u 2). pose proof (Nat.mod_upper_bound u 2 ltac:(lia)).
 destruct a as [g|];[|congruence]. unfold thirdDate in S. destruct b;cbn [lin3e257_budget.phaseR] in S;lia.
Qed.
(* At an even date the slot ends in a fee, and the two prices before y
   made the older word if there is one. *)
Lemma slot_fee : u mod 2=0 -> exists g b,
 returnFields d r u=(lin3e525_tick.sixGap P,Some g,b) /\
 lin3xv7_root.slotPrice P (rowPrice d r (u-2)) (rowPrice d r (u-1)) g b.
Proof.
 intro Ew. pose proof slot_phase as (_ & S3). pose proof slot_good as Bg. pose proof (Nat.div_mod_eq u 2). pose proof (third_tail u ltac:(lia)).
 assert (S2:u=thirdDate h+1 \/ u=thirdDate h+3) by (unfold thirdDate in *;lia).
 assert (Fs:returnFields d r u=lin3i09_fee.phase d r h (u-thirdDate h)) by (rewrite <-lin3i09_fee.fields_at by lia;f_equal;lia).
 rewrite Fs in Bg|-*. destruct S2 as [E|E].
 - replace (u-thirdDate h) with 1 in * by lia.
   do 2 eexists. split;[reflexivity|]. exact (conj (proj2 Bg) I).
 - replace (u-thirdDate h) with 3 in * by lia. replace (u-2) with (S (thirdDate h)) by lia. replace (u-1) with (S (S (thirdDate h))) by lia.
   do 2 eexists. split;[reflexivity|]. split;[exact (proj2 Bg)|]. split;[reflexivity|]. split;apply Early;lia.
Qed.
(* ---- a price above AP, at an odd date or from 8.67 X on *)
Lemma lean_given : (AP P<y)%Z -> (u mod 2=0 -> (867*X<=100*y)%Z) -> placed d r u.
Proof.
 intros Mi Ew. pose proof Rd as (_ & Rp & Li & Mk). pose proof (k_adic _ _ _ _ H) as Ad.
 pose proof slot_good as Bg. destruct (returnFields d r u) as [[G a] b] eqn:Fields.
 destruct (lin3xx4_read.lean_visit d r u (u/2) fb G a b V Rp (lin3xw4_visit.half u)
   (fun i I=>Du u i (le_n _) (Nat.lt_le_incl _ _ I)) Li (Mk u (u/2) (le_n _) (le_n _))
   (conj Mi Tl) Ad Bg (fun N=>Ew (fee_even G a b Fields N))) as (S0 & Turn & Read).
 exact (given _ S0 (fun fr=>lin3xx4_read.dropFront fr a b) Fields Turn Read).
Qed.
(* The word falls into the gap of the fee. Above AP the climber enters
   one marker further on. Up to 15 A=512 X the fall ends on a strip;
   beyond, the register loses P - f sizes and dies between the markers of
   the train: its own train and the rest of the old one stay behind. *)
Lemma fall_given : u mod 2=0 -> (352*X<15*chargeAt P y)%Z -> (100*y<867*X)%Z -> placed d r u.
Proof.
 intros Ew Lo Top. pose proof Rd as (_ & Rp & Li & Mk). destruct (slot_fee Ew) as (g & b & Fields & Ok).
 pose proof (k_adic _ _ _ _ H) as Ad. pose proof (k_floor _ _ _ _ H) as Hf. pose proof (k_wind _ _ _ _ H) as W.
 pose proof (proj1 Ad) as Fo. pose proof (lin3h78_wide.ap_form P (proj1 RA)) as Af.
 destruct (lin3xw4_res.window_width P (dh d) y W) as (H2 & H3).
 assert (F2:2*fb<=P) by (destruct Fo as (_ & _ & Fl & _);pose proof (Nat.div_mod_eq P 2);lia).
 assert (Y9:(y<=9*X)%Z) by lia.
 assert (Side:exists far:bool,if far then (AP P<y)%Z else (y<=AP P)%Z)
   by (destruct (Z_lt_ge_dec (AP P) y);[exists true|exists false];lia).
 destruct Side as (far & Side).
 assert (Scan:lin3xu2_row.rowScan far P (dlo d) (rowIn d r u) (lin3e594_prefix.saved d r u (u/2))).
 { destruct far;[exact (lin3xw4_visit.high_scan d r u (u/2) V Rp (lin3xw4_visit.half u) Li ltac:(lia)
     (fun i I=>Du u i (le_n _) (Nat.lt_le_incl _ _ I)) (Mk u (u/2) (le_n _) (le_n _)) (conj Side Y9))|exact (lin3xw4_visit.short_scan d r u V Du Side)]. }
 pose proof (proj1 (lin3e675_drop.saved_next d r u (u/2) (proj1 V) (lin3xw4_visit.half u))) as E.
 change (lin3e573_order.valueAt d r u (u/2)) with y in E.
 pose proof (lin3xu2_row.scan_contact far _ _ _ _ Scan (lin3xw4_visit.row_floor d r u V)) as Sl. rewrite E in Sl.
 destruct (Z_le_gt_dec (15*chargeAt P y) (512*X)) as [Up|Hi].
 - destruct (lin3xy4_cell.strip_of P fb y Ad (conj Lo Up)) as (j & J2 & On).
   assert (J1:far=true -> 1<=j).
   { intros ->. destruct j;[|lia]. apply lin3xu2_core.strip_zero in On. unfold lin3e772_index.chargeAt,lin3e774_residue.scale in On. lia. }
   pose proof (fun T=>lin3xu2_row.strip_turn far P (dh d) (dlo d) _ _ g b T j Scan J1 H2 ltac:(lia)) as Turn. cbv zeta in Turn. rewrite E in Turn.
   refine (given _ _ _ Fields (fun T=>Turn T W On (lin3xv7_root.end_enough P g b (proj1 RA) Ok)) _).
   exact (lin3xy4_cell.strip_read far P fb (dh d) j y g b _ _ RA D4 Fo W ltac:(lia) J2 J1 Sl On Ok (k_fee _ _ _ _ H)).
 - apply Z.gt_lt in Hi. destruct far;[|unfold lin3e772_index.chargeAt in Hi;lia].
   pose proof (lin3xx3_deep.deep_numbers P fb (dh d) y Fo
     (fun t T=>lin3xz3_num.above_empty P fb y Ad t T (proj2 (Z.lt_0_sub _ _) Hi)) (proj1 RA) W Hf Sl Hi Y9) as Nm.
   pose proof (fun T=>lin3xu2_row.train_turn P (dh d) (dlo d) _ _ g b T (P-fb-1) Scan H2 ltac:(lia)) as Turn. cbv zeta in Turn. rewrite E in Turn.
   refine (given _ _ (fun _=>lin3ya4_miss1.wordFront FV b) Fields (fun T=>Turn T W Hi (lin3xx3_deep.all_fell P fb y Nm)) _).
   destruct Ok as (((A & B) & Se) & _). pose proof (lin3ya4_miss1.unit_low P b). pose proof (lin3xx3_fit.floor_le P fb Fo).
   exact (lin3xx3_fall.fall_read P fb g b Fo Big ltac:(unfold lin3xx3_fit.fitF;lia) Se y Nm).
Qed.
(* Away from 0 mod 4 the slot has room for one more visit, at an even date
   for a price up to 15 A=352 X. The visit leaves the slot of the next date. *)
Lemma quiet_slot : u mod 4<>0 -> (y<=AP P)%Z -> (u mod 2=0 -> (15*chargeAt P y<=352*X)%Z) -> exists G a b,
 returnFields d r u=(G,a,b) /\ lin3e525_tick.slotRoom P y G a b /\
 lin3ya4_miss1.slotOK P (lin3e525_tick.nextSlot P y (G,a,b)) /\ lin3ya4_miss1.slotLow P (lin3e525_tick.nextSlot P y (G,a,b))=P+3.
Proof.
 intros M Cap Ch. pose proof slot_good as Ok. pose proof slot_phase as (S & S3).
 assert (N:lin3e257_budget.phaseR (returnFields d r u)<>3).
 { rewrite S. pose proof (Nat.div_mod_eq u 4). pose proof (Nat.mod_upper_bound u 4 ltac:(lia)). unfold thirdDate in *. lia. }
 destruct (returnFields d r u) as [[G a] b] eqn:Fields. exists G,a,b. split;[reflexivity|].
 split;[exact (lin3w12_rowg.slot_room P y G a b RA Ok N Y0 (fun F=>Ch (fee_even G a b Fields F)))|].
 split;[exact (lin3w12_rowg.slot_next P y _ RA D4 (conj Y0 Cap) last_digit N Ok)|].
 destruct a as [g|],b as [w|];try reflexivity. destruct (N eq_refl).
Qed.
(* ---- a small price away from 0 mod 4: the visit of a paid row. At an odd date one saved marker stands in front of the new slot. *)
Lemma quiet_given : u mod 4<>0 -> (y<=AP P)%Z -> (u mod 2=0 -> (15*chargeAt P y<=352*X)%Z) -> placed d r u.
Proof.
 intros M Cap Ch. destruct (quiet_slot M Cap Ch) as (G & a & b & Fields & Room & Slot & Low). set (v:=lin3e525_tick.nextSlot P y (G,a,b)) in *.
 pose proof (proj1 (lin3e675_drop.saved_next d r u (u/2) (proj1 V) (lin3xw4_visit.half u))) as E.
 change (lin3e573_order.valueAt d r u (u/2)) with y in E.
 pose proof (fun T=>lin3e675_drop.quiet_turn P _ _ _ G a b T (lin3xw4_visit.short_scan d r u V Du Cap)) as Turn.
 cbv zeta in Turn. rewrite E in Turn. fold v in Turn.
 refine (given _ _ (fun fr=>lin3ya4_miss1.afterSlot fr v) Fields (fun T=>Turn T Room) _).
 pose proof (lin3ya4_miss1.slot_both P _ ltac:(lia) (lin3ya4_miss1.slot_size _ _ Slot)) as Read. rewrite Low in Read.
 destruct a as [g0|].
 - refine (lin3ya4_miss1.both_more _ _ _ _ _ _ _ _ _ Read _ _ _);lia.
 - refine (lin3ya4_miss1.both_more _ _ _ _ _ _ _ _ _ (lin3ya4_miss1.both_markers _ _ (3*P+12) P [_] _ _ ltac:(lia)
     (Forall_cons _ (proj1 (lin3e715_saved.tagged_price P y (proj1 RA) D4 (conj Y0 Cap) last_digit)) (Forall_nil _)) ltac:(lia) Read) _ _ _);cbn [length];lia.
Qed.
End Row.
(* One turn of an unpaid row. This holds at the root as well as on the
   rows above it: nothing uses the position of the row in a stack. *)
Theorem unpaid_turn d r u fb : freeRow d r u fb -> placed d r u.
Proof.
 intro H. set (y:=rowPrice d r u). set (X:=(4^Z.of_nat (dP d))%Z).
 pose proof (Nat.div_mod_eq u 2). pose proof (Nat.mod_upper_bound u 2 ltac:(lia)).
 pose proof (lin3h78_wide.ap_form _ (proj1 (k_reg _ _ _ _ H))) as Af.
 pose proof (lin3w11_rows.size_pow _ (proj1 (proj1 (k_reg _ _ _ _ H)))) as Xp.
 destruct (Z_lt_ge_dec (100*y) (867*X)) as [B|B];[|exact (lean_given d r u fb H ltac:(lia) (fun _=>Z.ge_le _ _ B))].
 assert (M4:u mod 2=1 -> u mod 4<>0) by (pose proof (Nat.div_mod_eq u 4);lia).
 destruct (Nat.eq_dec (u mod 2) 1) as [Od|Ew].
 - destruct (Z_lt_ge_dec (AP (dP d)) y) as [Mi|Cap];[|exact (quiet_given d r u fb H (M4 Od) (Z.ge_le _ _ Cap) ltac:(lia))].
   exact (lean_given d r u fb H Mi ltac:(lia)).
 - destruct (Z_lt_ge_dec (352*X) (15*chargeAt (dP d) y)) as [Lo|Ch];[exact (fall_given d r u fb H ltac:(lia) Lo B)|]. apply Z.ge_le in Ch.
   exact (quiet_given d r u fb H (fun M=>k_call _ _ _ _ H M Ch) ltac:(unfold lin3e772_index.chargeAt in Ch;lia) (fun _=>Ch)).
Qed.
(* The date bound gives the floor of the price and the fee before it.
   The same estimate covers the current price and its distance to the toll. *)
Theorem free_at k i r u : let d:=mkLd k i in let f:=lin3xz3_adic.floorR k i in i+4<=k -> lin3xw7_clock.dateOK k i u ->
 lin3e42_fast.RegA (dP d) -> lin3e725_tag.plainRow d r ->
 dh d<f /\ lin3xz3_num.adicAt (dP d) f (rowPrice d r u) /\
 lin3xy4_cell.clearFee (dP d) (rowPrice d r u) (rowPrice d r (u-2)) (rowPrice d r (u-1)).
Proof.
 intros d f I Day RA Pl. pose proof (proj1 (proj1 Pl)) as Ld.
 assert (Age:forall v,u<=v+3 ->
   (Z.of_nat (k+i+10)<=2^Z.of_nat i*Z.of_nat (v-v/2))%Z).
 { intros v L. pose proof (lin3xw7_clock.elapsed k i u (v-v/2) I Day ltac:(pose proof (Nat.Div0.mul_div_le v 2);lia)) as A.
   apply Nat2Z.inj_le in A. rewrite Nat2Z.inj_mul,Nat2Z.inj_pow in A. lia. }
 split;[change (dh d) with (span k i);unfold f,span,lin3xz3_adic.floorR;lia|]. split.
 - apply (lin3xz3_adic.value_adicAt k i I r u (u/2) Ld);[apply Nat.Div0.div_le_upper_bound;lia|apply Age;lia].
 - refine (lin3xy4_cell.thin_none k i _ _ _ _ I eq_refl _ RA).
   assert (Both:forall v,u<=v+3 ->
     (2^(16*(Z.of_nat k+Z.of_nat i+10)) | rowPrice d r v-lin3e39_inst.cT k i)%Z).
   { intros v L. exact (lin3xz3_adic.marked k i I r v (v/2) Ld
       ltac:(apply Nat.Div0.div_le_upper_bound;lia) (Age v L)). }
   split;apply Both;lia.
Qed.
End lin3zg_free.

Module lin3xz1_state.
(* The table of a level, and the turn that a row takes at its stop. *)
Import lin3r_rules lin3e41_tow lin3e20_zone lin3e570_row lin3xy2_tape lin3e729_caller lin3zg_free.
(* What the entry i of the table gives at its date u, with the deadline
   m and the value r. Either all dates before u are paid, or the date before
   u was an unpaid call and the price at u pays the toll. The last entry
   below the contact row stops at 49, 50 or 51, so it makes ten calls. *)
Import lin3e653_start lin3e573_order.
Import lin3e588_cost lin3e636_base.
Local Notation tier := lin3xw4_res.tier.
Record facts k i r u m : Prop := {
 row_date : lin3xw7_clock.dateOK k i u; row_plain : lin3e725_tag.plainRow (tier k i) r; row_due : u<=m;
 row_over : u<m -> (dM (tier k i)<rowPrice (tier k i) r u)%Z /\ (u mod 4=0 -> ~callable (tier k i) (rowPrice (tier k i) r u));
 row_top : i+4=k -> u<52;
 row_funded : lin3x17_row.rowPrefix (tier k i) (capital (tier k i) r) r (u-2);
 row_last : (rowPrice (tier k i) r (u-1)<=dM (tier k i))%Z \/
  lin3xw7_clock.dateOK k i (u-1) /\ (u-1) mod 4=0 /\ callable (tier k i) (rowPrice (tier k i) r (u-1)) /\
  (lin3e227_upper.tollL (dP (tier k i))<=rowPrice (tier k i) r u)%Z }.

(* The table of a level. C is the first unpaid date of the root and q its deadline. *)
Theorem table o k q i : lin3e671_law.rootDateO o k<=q -> i+4<=k ->
 facts k i (stackValue o k i) (stopAt o k q i) (dueAt o k q i).
Proof.
 intros L I. assert (K:4<=k) by lia. destruct (lin3xw7_top.calendar o k q K L) as (_ & Day & Dates).
 destruct (stop_spec o k q i) as (B & Stop & Paid).
 pose proof (Day i ltac:(lia)) as Date.
 set (u:=stopAt o k q i) in *. pose proof (lin3xw7_clock.date_low _ _ _ Date ltac:(lia)) as Start.
 pose proof (lin3ex6u_c_h50_bridge.fund_through _ _ _ _ (lin3e648_mark.inward o k i ltac:(lia) ltac:(lia)) (u-2)
   (paid_before o k K i u (u-2) ltac:(lia) Paid ltac:(lia))) as Full.
 refine (Build_facts _ _ _ _ _ Date (lin3f59_rows.plain_prefix k i _ _ _ ltac:(lia) Full) B Stop _ _ _).
 - intro E. pose proof (Dates i I) as H. replace (k-4-i) with 0 in H by lia. change (4^0) with 1 in H. fold u in H. lia.
 - rewrite <-(lin3ex6u_c_h50_bridge.base_mass _ _ _ _ Full) in Full. exact Full.
 - destruct (Z_le_gt_dec (priceOf o k i (u-1)) (dM (tier k i))) as [P|P];[left;exact P|right]. apply Z.gt_lt in P.
   pose proof (Paid (u-1) ltac:(lia)) as W. pose proof (after_call o k K i (u-1) ltac:(lia) W P) as T. replace (S (u-1)) with u in T by lia.
   destruct (unpaid_call o k i (u-1) W P) as (M & Ch). refine (conj _ (conj M (conj Ch T))).
   apply Nat.nle_gt. intro H. pose proof (lin3xw7_top.paid_through o k i (u-1) K ltac:(lia) H). lia.
Qed.

Local Notation atDate := lin3xy0_link.atDate.
(* The same one-step walk handles every turn after placement, from
   the first possible stopping date to the caller's last request. *)
Lemma resume d r u m a S0 A R z c : lin3e41_tow.LvD d ->
 placement d r u a S0 -> a<=m ->
 (forall j,a<=j<m -> lin3xy0_link.stepAt d r u a S0 j) ->
 lin3i36_visit.visitsV (dP d) (rowIn d r) m A ->
 A R u z c -> returnedRow d r u z [] ->
 exists dst,c -[tm]->* dst /\ A (atDate d r u a S0 m R) m [] dst /\ (u<m -> c -[tm]->+ dst).
Proof.
 intros D Born L More [Flex Walk] Start Rt.
 pose proof Rt as (Pres & View & Tail).
 pose proof (lin3e732_parent.clock_keep d r u z R Pres) as Old.
 rewrite View,Tail in Old. change (runsZ (Pnx (dP d)) [] R) with R in Old.
 assert (First:exists s,c -[tm]->* s /\ A (atDate d r u a S0 a R) a [] s /\ (u<a -> c -[tm]->+ s)).
 { unfold atDate,lin3e766_roll.afterPasses. rewrite Nat.sub_diag.
   destruct Born as [(-> & ->)|(E & Turn)].
   - exists c. split;[constructor|]. split;[exact (Flex _ _ _ _ _ [] Start Old)|lia].
   - subst a.
     pose proof (Turn R) as Act. unfold turnsOn,lin3e675_drop.rowTurn in Act.
     rewrite (proj2 (lin3e675_drop.saved_next d r u (u/2) D (lin3xw4_visit.half u))) in Act.
     destruct (Walk _ _ _ _ _ _ L (Flex _ _ _ _ _ [] Start Old) Act) as (s & Path & Next).
     exists s. exact (conj (progress_evstep _ _ _ Path) (conj Next (fun _=>Path))). }
 exact (lin3e716_iter.walk_interval A _ _ u a m (fun j=>atDate d r u a S0 j R) c Walk L
   (fun j J=>More j J R) First).
Qed.
End lin3xz1_state.

Module lin3xy2_rows.
(* Readiness follows from the common lower bound on the date. In
   particular it is available at a tied row before any turn is taken. *)
Import lin3e41_tow lin3e570_row lin3e565_seed lin3e565_tail lin3e227_upper lin3e653_start lin3e729_caller lin3zg_free lin3xz1_state.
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
   pose proof (lin3f56_lean.old_value d r u j (proj1 Pl) Rp J). lia. }
 pose proof (Step 0 ltac:(lia)). pose proof (Step 1 ltac:(lia)).
 pose proof (Step 2 ltac:(lia)). pose proof (Step 3 ltac:(lia)).
 pose proof (lin3e573_order.mark_order d r u 4 u (u/2) V Capital
   ltac:(lia) (lin3w11_rows.half_le _) (le_n _) ltac:(apply Nat.div_le_lower_bound;lia)) as B.
 fold v in B. pose proof (lin3h78_wide.toll_form _ Sz). change (lin3e227_upper.tollL (dP d)<=v (u/2)%nat)%Z. lia.
Qed.

Section Row.
Variables (k i:nat) (r:Z) (u m:nat).
Hypothesis I : i+4<=k.
Let K : 4<=k := Nat.le_trans _ _ _ (Nat.le_add_l 4 i) I.
Local Notation d := (lin3xw4_res.tier k i).
Hypothesis Facts : facts k i r u m.
Local Notation h := (thirdLength u).
Local Notation y := (rowPrice d r u).
Local Notation P := (dP d).
Let Date := row_date _ _ _ _ _ Facts.
Let Pl := row_plain _ _ _ _ _ Facts.
Let Prefix := row_funded _ _ _ _ _ Facts.
Let F49 := lin3xw7_clock.date_low _ _ _ Date I.
Lemma reg : lin3e42_fast.RegA P.
Proof. exact (lin3e42_fast.regA_PL k (S i) ltac:(lia)). Qed.
Lemma full : (rowPrice d r (u-1)<=dM d)%Z -> forall a,1<=a<u -> rowFund d r a.
Proof. intros L a A. exact (lin3ex6u_c_h50_bridge.rect_fund _ _ _ _ (lin3ex6u_c_h50_bridge.fund_through _ _ _ _ Prefix _ L) a ltac:(lia)). Qed.
(* A call at the date u-1 may be unpaid. It closes a block all the same, and
   the slot is then the gap that came back. *)
Lemma ends : (rowPrice d r (u-1)<=dM d)%Z \/
 u=thirdDate h /\ lin3e583_block.routePaid d r h /\ lin3ya4_miss1.slotSeen P (returnFields d r u).
Proof.
 destruct (row_last _ _ _ _ _ Facts) as [L|(D1 & M & Ch & _)];[left;exact L|right].
 pose proof (third_tail u ltac:(lia)) as Q. pose proof (Nat.div_mod_eq (u-1) 4).
 assert (E:u=thirdDate h) by (unfold thirdDate in *;lia). split;[exact E|].
 assert (E1:u-1=lin3e566_core.localDate h+3) by (unfold thirdDate in *;unfold lin3e566_core.localDate;lia). rewrite E1 in D1,Ch.
 destruct (lin3xv7_slot.last_call d r (lin3e566_core.localDate h) reg Pl (lin3e729_row.lands _ _ _ (lin3xw4_res.tier_ready k i r _ K ltac:(lia) D1))
   (fun v V=>lin3ex6u_c_h50_bridge.rect_fund _ _ _ _ Prefix v ltac:(lia)) ltac:(unfold lin3e566_core.localDate;lia) Ch) as (Pay & Gr & Gl & Gh).
 split;[exact Pay|]. rewrite (lin3e570_block.kept_gap d r h (proj1 (proj2 (proj1 (proj1 Pl))))) in *.
 pose proof (lin3i09_fee.fields_at d r h 0 (Nat.le_0_l _)) as F. rewrite Nat.add_0_r,<-E in F. rewrite F.
 pose proof (lin3e93_sweep.four_pos P). split;[split;[nia|exact Gh]|exact Gr].
Qed.
Lemma blocks j : j<=h -> lin3e583_block.routePaid d r j.
Proof.
 intro J. pose proof (third_tail u ltac:(lia)) as Q. unfold thirdDate in Q. destruct ends as [L|(E & Pay & _)].
 - apply (lin3ex6u_c_h50_bridge.rect_paid _ _ _ _ (lin3ex6u_c_h50_bridge.fund_through _ _ _ _ Prefix _ L));lia.
 - destruct (Nat.eq_dec j h) as [->|N];[exact Pay|]. apply (lin3ex6u_c_h50_bridge.rect_paid _ _ _ _ Prefix). lia.
Qed.
Lemma since x : thirdDate h<=x<u -> rowFund d r x.
Proof. intro X. destruct ends as [L|(E & _)];[apply (full L);unfold thirdDate in X;lia|lia]. Qed.
Lemma seen : lin3ya4_miss1.slotSeen P (returnFields d r u).
Proof.
 destruct ends as [L|(_ & _ & S)];[|exact S]. pose proof (third_tail u ltac:(lia)). apply lin3ya4_miss1.slot_size.
 exact (lin3w12_rowg.slot_any d r h reg (proj1 (proj2 Pl)) (proj1 (proj2 (proj1 (proj1 Pl)))) (u-thirdDate h) u ltac:(lia) ltac:(lia)
   (fun a=>lin3i12_fee.basic_early d r u a Pl (full L))).
Qed.
Lemma before_low : (rowPrice d r (u-1)<=6*4^Z.of_nat P)%Z.
Proof.
 pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)). destruct (row_last _ _ _ _ _ Facts) as [L|(_ & _ & Ch & _)].
 - pose proof (lin3e288_class.max_width d (proj1 (proj1 Pl))). lia.
 - unfold callable,lin3e772_index.chargeAt in Ch. lia.
Qed.
Lemma clear_at v : u<=v -> lin3f56_lean.clearOK d r v.
Proof. exact (lin3xz3_adic.clear_after k i r u v I Pl Date). Qed.
Lemma ready : lin3e729_row.readyRow d r u.
Proof. exact (lin3xw4_res.tier_ready k i r u K ltac:(lia) Date). Qed.
Lemma free : u<m -> (y<tollL P)%Z -> lin3zg_free.freeRow d r u (lin3xz3_adic.floorR k i).
Proof.
 intros L Low. destruct (lin3zg_free.free_at k i r u ltac:(lia) Date reg Pl) as (Floor & Adic & Fee).
 destruct (row_over _ _ _ _ _ Facts L) as (Over & Call).
 assert (F:forall a,1<=a<u -> rowFund d r a) by (apply full;destruct (row_last _ _ _ _ _ Facts) as [A|(_ & _ & _ & T)];[exact A|lia]).
 refine (lin3zg_free.Build_freeRow _ _ _ _ reg Pl ready ltac:(lia) F (clear_at _ (Nat.le_succ_diag_r _)) Over Low Call _ Floor Adic Fee).
 destruct ready as (_ & _ & _ & Mk). exact (lin3xw4_res.tier_seeds k i K ltac:(lia) y (Mk u (u/2) (le_n _) (le_n _))).
Qed.
(* The turn at the date u, for the root and for every row. A row that pays
   its toll keeps its slot. A price below the toll leaves time for one more
   turn. *)
Theorem choose : (u=m -> (tollL P<=y)%Z) -> exists a S0 F,
 placement d r u a S0 /\ a<=m /\ lin3xy0_link.slotLaw d r u a S0 F.
Proof.
 intro Tie. pose proof (row_due _ _ _ _ _ Facts) as U. destruct (Z_le_gt_dec (tollL P) y) as [Charge|Low].
 - pose proof (proj1 (proj1 reg)) as Size. pose proof before_low as B. pose proof (lin3h78_wide.ap_form _ (proj1 reg)). pose proof (lin3w11_rows.size_pow _ Size).
   do 3 eexists. split;[left;split;reflexivity|]. split;[exact U|].
   exact (lin3xt0_krow.returned_law d r u Pl ltac:(lia) ltac:(lia) seen ltac:(lia) ready (clear_at _ (le_n _)) Charge).
 - apply Z.gt_lt in Low. assert (L:u<m) by lia.
   destruct (lin3zg_free.unpaid_turn d r u _ (free L Low)) as (a & S0 & F & Born & Law).
   exists a,S0,F. split;[exact Born|]. split;[|exact Law]. destruct Born as [(-> & _)|(-> & _)];[exact U|exact L].
Qed.
End Row.
End lin3xy2_rows.

Module lin3xz1_pass.
(* A single traversal for the ordinary stacks and the line. At the
   tenth visit the starting dates, plus three, are 13 times a power
   of four. A row chooses its slot on top of whatever the stack above it leaves. *)
Import lin3b2_rle lin3e41_tow lin3e20_zone lin3e570_row lin3e570_ready lin3e565_seed lin3e565_tail lin3xy2_tape lin3i36_visit lin3zg_free lin3xz1_state
 lin3e636_base.
Local Notation rowRise := lin3xy0_link.rowRise.
Local Notation atDate := lin3xy0_link.atDate.
Import lin3h53_stack.
(* One row under any stack L: the walk of the stack ends at the last
   call h of the row, and the row then walks to its own date m. *)
Theorem row_walk d r u m a S0 L W v h X : thirdLength u=h -> lin3e42_fast.RegA (dP d) -> 9<=u -> u<=m ->
 (forall l,l<=h -> lin3e583_block.routePaid d r l) -> (forall x,thirdDate h<=x<u -> rowFund d r x) ->
 placement d r u a S0 -> a<=m -> (forall j,a<=j<m -> lin3xy0_link.stepAt d r u a S0 j) ->
 rowsPassM (Pnx (dP d)) (childClock d r) L W v h X ->
 rowsPassM (dP d) (rowIn d r) (fun A=>L (overV A d r)) W u m (fun T=>atDate d r u a S0 m (X T)).
Proof.
 intros <- Reg U D Pay Fund Birth At More Forward A R w s V Below. pose proof (third_tail u U) as Ph.
 pose proof (over_visits A d r m (thirdLength u) Reg ltac:(lia) Pay V) as V2.
 destruct (Forward _ R w s V2 Below) as (mid & Run & O & _).
 destruct (arrive d r (thirdLength u) u m A _ [] mid ltac:(lia) ltac:(lia) Fund V O) as (z1 & s1 & Run1 & Start & Rt).
 destruct (resume d r u m a S0 A _ z1 s1 (lin3e583_block.route_lv _ _ _ (Pay 0 (Nat.le_0_l _))) Birth At More V Start Rt) as (dst & Run2 & End & Go).
 pose proof (evstep_trans _ _ _ _ Run Run1) as Path.
 exists dst. split;[exact (evstep_trans _ _ _ _ Path Run2)|].
 split;[exact End|]. intro H. exact (evstep_progress_trans _ _ _ _ Path (Go H)).
Qed.
Definition reads c P gr n B := forall fr,exists out,lin3xv4_link.stackRead P c n gr fr out B.

(* A child's visit costs Pnx P + 4, exactly four passes of width P + 3.
   Of m passes, at most one more than m-u go to the return and four for
   each child visit. The reader has the rest. *)
Lemma charge d u m : 9<=u -> u<=m ->
 rowRise d u m+thirdLength u*(Pnx (dP d)+4)<=m*(dP d+4).
Proof.
 intros U L. pose proof (third_tail u U) as Tail. unfold thirdDate in Tail.
 pose proof (Nat.Div0.mul_div_le u 2) as H2. unfold lin3xy0_link.rowRise,lin3xy0_link.slotRise,Pnx.
 assert (Passes:m-u+4*thirdLength u+7<=m) by lia.
 pose proof (Nat.mul_le_mono_r _ _ (dP d+3) Passes) as B. lia.
Qed.
Import lin3e39_inst lin3e566_weight lin3e573_order.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation tier := lin3xw4_res.tier.
(* The table of a level: the root is the entry 0, the M rows above it
   follow, and the entry N = M+1 is the contact row. *)
Section Tower.
Import lin3e653_start.
Variables (o:bool) (k N q:nat).
Local Notation rs := (lin3e588_cost.stackValue o k).
Local Notation cut := (stopAt o k q).
Local Notation due := (dueAt o k q).
Local Notation R := (dP (tier k N)).
Local Notation toll i := (lin3e227_upper.tollL (dP (tier k i))).
Hypothesis K : 4<=k.
Hypothesis KN : k=N+3.
Hypothesis Late : lin3e671_law.rootDateO o k<=q.
Lemma inside i : i<N -> i+4<=k. Proof. lia. Qed.
Lemma entry i : i<N -> facts k i (rs i) (cut i) (due i).
Proof. intro I. exact (table o k q i Late (inside i I)). Qed.
Definition tied i := cut i=due i -> (toll i<=rowPrice (tier k i) (rs i) (cut i))%Z.

(* The masses of two neighbours fix the marker 0 of the upper one: the
   price at the date 4t bounds it at the date t-3, in either direction. *)
Lemma adjacent i t : S i<N -> 3<=t ->
 let x:=rowPrice (tier k i) (rs i) (4*t) in let x':=valueAt (tier k (S i)) (rs (S i)) (t-3) 0 in
 let X:=(4^Z.of_nat (dP (tier k i)))%Z in let X':=(4^Z.of_nat (dP (tier k (S i))))%Z in
 (X<=8*x -> X'<=4*x')%Z /\ (x<=15*X -> x'<=64*X')%Z.
Proof.
 intros I T x x' W W'. apply (lin3exv_edge.next_row k i x x' ltac:(lia)). unfold x,x'. pose proof (entry i ltac:(lia)) as [Day _ _ _ _ Paid _]. pose proof Paid as (D & _ & Pos & _).
 pose proof (lin3xw7_clock.date_low _ _ _ Day ltac:(lia)) as F49.
 destruct (row_funded _ _ _ _ _ (entry (S i) I)) as (D' & _).
 change (rowPrice (tier k i) (rs i) (4*t)) with (valueAt (tier k i) (rs i) (4*t) (4*t/2)).
 replace (4*t/2) with (2*t) by (apply (Nat.div_unique _ _ _ 0);lia).
 pose proof (mass_mark (tier k i) (rs i) (4*t) (2*t) D ltac:(lia)) as X.
 pose proof (mass_mark (tier k (S i)) (rs (S i)) (t-3) 0 D' ltac:(lia)) as Y.
 assert (Next:capital (tier k (S i)) (rs (S i))=childWeight (dP (tier k i)) (dlam (tier k i)) (capital (tier k i) (rs i)))
  by (exact (lin3h42_mass.clock_mass _ _ _ _ Paid ltac:(lia))).
 rewrite Next in Y. unfold lin3exv_edge.linked.
 change ((0<=capital (tier k i) (valueAt (tier k i) (rs i) (4*t) (2*t)))%Z /\
  (lin3exv_law.mm (lamT i)^3*capital (tier k (S i)) (valueAt (tier k (S i)) (rs (S i)) (t-3) 0)=
   lin3exv_law.Sp (lamT i)*lin3exv_law.Gr (lamT i) (4^Z.of_nat (lin3e38_lvl.PL k (S i)))*capital (tier k i) (valueAt (tier k i) (rs i) (4*t) (2*t)))%Z).
 split.
 - rewrite X. exact (Z.mul_nonneg_nonneg _ _ (lin3w11_rows.gain_nn _ _ _ (proj1 (proj2 D))) Pos).
 - rewrite X,Y. exact (lin3exv_rows.four_exact (lin3e38_lvl.PL k (S i)) (lamT i) (capital (tier k i) (rs i)) t T).
Qed.
(* The two consecutive multiples of four bracket the stop. The upper one
   pays any tie, the lower one bounds the last fee. *)
Lemma marks i : tied i -> S i<N -> tied (S i) /\ lin3f27_link.feeBound (tier k (S i)) (rs (S i)) (due (S i)-1).
Proof.
 intros Tie I. assert (I0:i<N) by lia.
 pose proof (entry i I0) as Fa. pose proof Fa as [Date Pl Le Stop _ _ _].
 assert (Ep:dP (tier k i)=lin3e38_lvl.PL k (S i)) by reflexivity.
 assert (Ec:dM (tier k i)=lin3e586_gain.ceiling (lin3e38_lvl.PL k (S i))) by reflexivity.
 destruct (lin3e669_origin.table_rapid k i ltac:(lia)) as (_ & _ & _ & A & T & _).
 destruct (entry (S i) I) as [Day Pn Le' _ _ _ _].
 assert (En:dP (tier k (S i))=lin3e38_lvl.PL k (S (S i))) by reflexivity.
 pose proof (lin3e669_origin.table_rapid k (S i) ltac:(lia)) as Ra.
 pose proof (proj1 Pl) as (V & _ & Pos & _).
 set (d:=tier k i) in *. set (r:=rs i) in *. set (u:=cut i) in *.
 pose proof (lin3xw7_clock.date_low _ _ _ Day ltac:(lia)) as F1.
 pose proof (lin3xw7_clock.date_low _ _ _ Date ltac:(lia)) as F.
 assert (H:due (S i)=thirdLength u) by reflexivity.
 pose proof (third_tail u ltac:(lia)) as Q. unfold thirdDate in Q.
 set (t:=thirdLength u+3).
 pose proof (adjacent i t I ltac:(unfold t;lia)) as (Floor & _). fold d r in Floor.
 replace (t-3) with (due (S i)) in Floor by (unfold t;lia).
 split.
 - intro E. rewrite E. apply (lin3xy2_rows.tie _ _ (due (S i)) ltac:(lia) Pn Ra).
   apply Floor. clear Floor.
   pose proof (row_order d r u (4*t) V Pos ltac:(unfold t;lia)).
   unfold tied in Tie. fold d r u in Tie.
   rewrite Ec in Stop,A. rewrite Ep in *. unfold lin3e586_gain.ceiling in Stop,A. pose proof (fun L=>proj1 (Stop L)). clear Stop.
   pose proof (lin3w11_rows.size_pow _ (proj1 (proj1 (lin3e42_fast.regA_PL k (S i) ltac:(lia))))). lia.
 - clear Floor t. set (t:=thirdLength u+2). replace (due (S i)-1) with (t-3) by (unfold t;lia).
   pose proof (adjacent i t I ltac:(unfold t;lia)) as (_ & Cap). fold d r in Cap.
   pose proof (row_order d r (4*t) (u-1) V Pos ltac:(unfold t;lia)). pose proof (lin3xy2_rows.before_low _ _ _ _ _ (inside i I0) Fa) as B. fold d r u in B.
   pose proof (Z.pow_nonneg 4 (Z.of_nat (dP d)) ltac:(lia)).
   pose proof (proj2 (lin3e297_threshold.costs_positive _ (proj1 (lin3e42_fast.regA_PL k (S (S i)) ltac:(lia))))) as Toll. rewrite <-En in Toll.
   unfold lin3f27_link.feeBound. rewrite lin3e93_sweep.p4_eq. specialize (Cap ltac:(lia)). lia.
Qed.

(* What the a rows from the entry i on give to the entry below: they walk
   to their deadline, and a register reads what they leave. *)
Definition served c i a :=
 let d:=tier k i in let r:=rs i in
 exists B gr,
  rowsPassM (dP d) (rowIn d r) (layersAt (tier k) rs i a) R (cut i) (due i) B /\
  gr+10*(R+4)<=due i*(dP d+4) /\ reads c (dP d) gr a B.
(* The same rows with the slot of the entry i in view. The root has no entry
   below it, so the induction ends with this statement. *)
Definition placedAt c i a :=
 let d:=tier k i in let r:=rs i in let u:=cut i in let P1:=dP (tier k (S i)) in
 exists v S0 F X gr,v<=due i /\ lin3xy0_link.slotLaw d r u v S0 F /\
  rowsPassM (dP d) (rowIn d r) (layersAt (tier k) rs i (S a)) R u (due i) (fun T=>atDate d r u v S0 (due i) (X T)) /\
  gr+10*(R+4)<=due (S i)*(P1+4) /\ reads c P1 gr a X.
Lemma contact c : 0<N -> served c N 0.
Proof.
 intro L. pose proof (row_top _ _ _ _ _ (entry (N-1) ltac:(lia))) as Final.
 pose proof (lin3xw7_clock.date_low _ _ _ (row_date _ _ _ _ _ (entry (N-1) ltac:(lia))) ltac:(lia)) as F49. specialize (Final ltac:(lia)).
 assert (E:due N=10).
 { replace N with (S (N-1)) at 1 by lia. change (thirdLength (cut (N-1))=10). symmetry. apply (Nat.div_unique _ _ _ (cut (N-1)-49));lia. }
 pose proof (proj1 (stop_spec o k q N)) as Top. rewrite E in Top.
 destruct (lin3xw7_top.calendar o k q K Late) as (_ & Low & _). specialize (Low N ltac:(lia)). unfold lin3xw7_clock.dateOK in Low.
 replace (k-3-N) with 0 in Low by lia. cbn [lin3e641_seed.bound_age] in Low.
 unfold served. rewrite E. replace (cut N) with 10 by lia. exists (fun X:list run=>X),0. split.
 - intros A Z t s (Fl & _) S1. exists s. split;[constructor|]. split;[exact (Fl _ _ _ _ _ [] S1 eq_refl)|lia].
 - split;[exact (le_n _)|]. intro fr. exists fr. exact (lin3xv4_state.stack_empty _ _ _).
Qed.
Lemma serve c i a : i<N -> placedAt c i a -> lin3f27_link.feeBound (tier k i) (rs i) (due i-1) -> served c i (S a).
Proof.
 intros I (v & S0 & F & X & gr & At & Law & Walk & Price & Back) Last.
 pose proof (entry i I) as Fa. pose proof (lin3xw7_clock.date_low _ _ _ (row_date _ _ _ _ _ Fa) (inside i I)) as F49.
 pose proof (proj1 (proj1 (lin3xy2_rows.reg _ _ _ _ _ (inside i I) Fa))) as Size. pose proof (row_due _ _ _ _ _ Fa) as D.
 unfold served. set (d:=tier k i) in *. set (r:=rs i) in *. set (u:=cut i) in *. set (m:=due i) in *.
 pose proof (lin3xy0_link.read_slot d r u m v S0 F ltac:(lia) ltac:(lia) At Law Last) as Read.
 eexists. exists (rowRise d u m+gr). split;[exact Walk|]. split.
 - pose proof (charge d u m ltac:(lia) D) as Cost. change (due (S i)) with (thirdLength u) in Price.
   change (dP (tier k (S i))) with (Pnx (dP d)) in Price. clear - Price Cost. lia.
 - intro fr. destruct (Back (lin3xy0_link.next (v=?m) F fr)) as (out & Wk). exists out.
   exact (lin3xv4_state.stack_cons (dP d) c a _ _ _ fr _ out _ X ltac:(lia) (Read c fr) Wk).
Qed.
Lemma place c i a : i<N -> tied i -> served c (S i) a -> placedAt c i a.
Proof.
 intros I Tie (X & gr & Forward & Price & Back). pose proof (entry i I) as Fa. pose proof (lin3xw7_clock.date_low _ _ _ (row_date _ _ _ _ _ Fa) (inside i I)) as F49.
 destruct (lin3xy2_rows.choose _ _ _ _ _ (inside i I) Fa Tie) as (v & S0 & F & Birth & At & Law).
 exists v,S0,F,X,gr. split;[exact At|]. split;[exact Law|]. split;[|exact (conj Price Back)].
 change (due (S i)) with (thirdLength (cut i)) in Forward.
 exact (row_walk _ _ (cut i) (due i) v S0 (layersAt (tier k) rs (S i) a) R _ _ X eq_refl (lin3xy2_rows.reg _ _ _ _ _ (inside i I) Fa) ltac:(lia) (row_due _ _ _ _ _ Fa)
   (lin3xy2_rows.blocks _ _ _ _ _ (inside i I) Fa) (lin3xy2_rows.since _ _ _ _ _ (inside i I) Fa) Birth At
   (fun j (J:v<=j<due i)=>lin3xy0_link.slot_turns (tier k i) (rs i) (cut i) v S0 F j Law (proj1 J)) Forward).
Qed.
(* The induction over the table, from the contact row down to any entry. *)
Theorem tower c a : forall i,i+S a=N -> tied i -> placedAt c i a.
Proof.
 induction a as [|a IH];intros i E Tie;apply place;[lia|exact Tie| |lia|exact Tie|].
 - replace (S i) with N by lia. exact (contact c ltac:(lia)).
 - destruct (marks i Tie ltac:(lia)) as (Next & Low). exact (serve c (S i) a ltac:(lia) (IH (S i) ltac:(lia) Next) Low).
Qed.
End Tower.
End lin3xz1_pass.
