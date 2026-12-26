(* lin3ya0_z_exeb_short: lin3exeb_short, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e257_measured lin3e395_band lin3e41_tow lin3e573_order lin3e584_row lin3e659_bound lin3e716_iter lin3e772_index lin3e9_unit lin3ex6_open lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base lin3ex6u_fast lin3ya0_z_ex6u_fast lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free lin3ex6u_y01h_orbit lin3ex6u_y01h_rows lin3exeb_sstep lin3ya0_z_exeb_sstep lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h92_meter lin3h94_tail lin3i22_rear lin3i42_link lin3xs6_z_i42_link lin3r_rules lin3v05_end lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3x03_ltwo lin3xs6_z_x03_ltwo lin3x03_mid lin3x07_short lin3xs6_z_x07_short lin3x07_site lin3xs6_z_x07_site lin3x28_full lin3xs6_z_x28_full lin3x31_line lin3xs6_z_x31_line lin3x32_frame lin3xs6_z_x32_frame lin3xd0_num lin3ya0_z_xd0_num lin3xd0_root lin3y01h_cap.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e41_tow lin3e573_order lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e9_unit.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e223_place.
From L3 Require Import lin3e716_iter.
From L3 Require Import lin3y01h_cap lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free.
From L3 Require Import lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3exeb_short.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation gfront := lin3i42_link.gfront.
Local Notation qeTwo := lin3x03_ltwo.qeTwo.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation twoTurns n := (lin3h94_tail.turnsLeftO true (S n) (S (lin3h05_origin.pairsO true (lin3h92_meter.lastTurnL (level n))))).
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Notation FV := lin3f27_link.FV.
Local Notation qeShort := lin3xs6_z_x07_short.qeShort.
Local Notation lineEntry := lin3x32_frame.lineEntry.
Local Notation emptyFront := lin3x31_line.emptyFront.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Definition shortBase (N:nat) (r:LineLevel) (rows:bool) : bool :=
 Nat.eqb (lT r) 3 &&& classT N r &&& lin3w48_c_y01g_num.sizeT 0 N (N-3) (lQ r) (lQ r) (cutZ r+1) &&&
 lin3ya0_z_w48_c_y01g_num.turnT (level N) (lQ r) &&& lin3w48_c_y01g_num.roomT (level N) (cutZ r+1) (lQ r) &&& lin3ya0_z_w48_c_y01g_num.zeroT0 (level N) (lQ r) &&&
 lin3ya0_z_xd0_num.shortT (level N) (2*lM r+7) &&& rows.
Definition rowsS (N:nat) (r:LineLevel) : bool :=
 rowsT (level N) (N-2) (indexC r) (lin3w48_c_y01g_num.scaleZ (level N)) (lM r) (idx (lU r)) (quo (lU r)) (datesZ (N-2) (lCut r)) (cutZ r-1) (lQ r).
Definition shortLineT (N:nat) (r:LineLevel) : bool :=
 match lS r with MergeFull => lin3ya0_z_w48_c_y01g_num.fullT (level N) (lQ r) &&& shortBase N r (rowsS N r) | _ => false end.
Section Level.
Variables (z:nat) (r:LineLevel).
Local Notation N := (S (S (S (S z)))).
Local Notation ka := (level N).
Hypothesis T : shortBase N r (rowsS N r)=true.
Local Notation m := (Z.to_nat (lM r)).
Local Notation C := (lin3x03_mid.cutDate m 3).
Local Notation QL := (lastTurnL (level N)).
Local Notation D := (datesZ (S (S z)) (lCut r)).
Local Notation h2x := (Z.to_nat (idx (lU r))).
Local Notation q2 := (Z.to_nat (quo (lU r))).
Local Notation c := (indexC r).
Lemma parts8 : lT r=3 /\ classT N r=true /\ lin3w48_c_y01g_num.sizeT 0 N (S z) (lQ r) (lQ r) (cutZ r+1)=true /\ lin3ya0_z_w48_c_y01g_num.turnT ka (lQ r)=true /\
 lin3w48_c_y01g_num.roomT ka (cutZ r+1) (lQ r)=true /\ lin3ya0_z_w48_c_y01g_num.zeroT0 ka (lQ r)=true /\ lin3ya0_z_xd0_num.shortT ka (2*lM r+7)=true /\ rowsS N r=true.
Proof. pose proof T as H. unfold shortBase in H. repeat rewrite lazy_and in H. rewrite Nat.eqb_eq in H. tauto. Qed.
Lemma class_all : ((1<=z /\ 9<=ka<=ka /\ ka mod 4=1 /\ 1000+4*ka<=m /\ Z.of_nat m=lM r)%nat /\ liftsAt ka) /\ (Z.of_nat ka<=Z.of_nat ka)%Z.
Proof.
 pose proof (proj1 (proj2 parts8)) as H. unfold classT in H. repeat rewrite lazy_and in H. destruct H as ((((A & O) & B) & E) & F).
 apply Nat.leb_le in A. apply Z.leb_le in B. apply Nat.eqb_eq in E. apply Z.leb_le in F. pose proof (Z2Nat.id (lM r) ltac:(clear - F;lia)) as V.
 assert (K:9<=ka) by (unfold level;clear - A;lia).
 split;[|exact B]. split;[repeat split;[clear - A;lia|exact K|apply le_n|exact E|clear - V F;lia|exact V]|]. exact (lin3ex6_open.ready_of _ O).
Qed.
Definition class_ok := proj1 class_all.
Lemma cap_t : (Z.of_nat ka<=Z.of_nat ka)%Z. Proof. exact (proj2 class_all). Qed.
Lemma ka_z : ka=S (S z)+6. Proof. unfold level. clear. lia. Qed.
Let V : Z.of_nat m=lM r := proj2 (proj2 (proj2 (proj2 (proj1 class_ok)))).
Let K : 9<=ka<=ka := proj1 (proj2 (proj1 class_ok)).
Let Lf := proj2 class_ok.
Lemma ka7 : 7<=ka. Proof. pose proof (proj1 K) as A. clear - A. lia. Qed.
Lemma cut_z : Z.of_nat C=cutZ r.
Proof. pose proof V as W. unfold lin3x03_mid.cutDate,cutZ. rewrite (proj1 parts8). clear - W. lia. Qed.
Definition startN : nat := 4*m+16.
Lemma start_z : Z.of_nat startN=(cutZ r+1)%Z.
Proof. pose proof cut_z as W. unfold startN,lin3x03_mid.cutDate in *. clear - W. lia. Qed.
Lemma turn_t : lin3ya0_z_w48_c_y01g_num.turnT ka (lQ r)=true. Proof. exact (proj1 (proj2 (proj2 (proj2 parts8)))). Qed.
Lemma last_z : Z.of_nat QL=lQ r. Proof. exact (proj2 (lin3ya0_z_w48_c_y01g_num.turn_ok _ _ turn_t)). Qed.
Lemma room_s : startN<QL /\ forall Q,Q<startN -> lin3h05_origin.roomAtO true N Q.
Proof. exact (lin3w48_c_y01g_num.room_ok N startN _ (lQ r) (proj1 K) (proj1 (proj2 (proj2 (proj1 class_ok)))) start_z last_z (proj1 (proj2 (proj2 (proj2 (proj2 parts8)))))). Qed.
Lemma room_c Q : Q<C -> lin3h05_origin.roomAtO true N Q.
Proof. intro H. apply (proj2 room_s). unfold startN,lin3x03_mid.cutDate in *. clear - H. lia. Qed.
Lemma zero_t : (lin3e573_order.valueAt (d0 N) (r0 N) QL 0<=lin3e9_unit.AP (upperP ka))%Z.
Proof. exact (lin3ya0_z_w48_c_y01g_num.zero_ok ka QL (lQ r) ka7 last_z (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 parts8))))))). Qed.
Lemma root_ok : lin3xd0_root.shortRootAt N m /\ (15*lin3e772_index.chargeAt (upperP ka) (lin3xd0_root.contactX N m)<=396*4^Z.of_nat (upperP ka))%Z.
Proof.
 apply (lin3ya0_z_xd0_num.shortRoot_ok N m (2*lM r+7) ka7 ltac:(pose proof V as W;clear - W;lia) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 parts8)))))))).
 pose proof (proj1 room_s) as H. unfold startN,lin3x03_mid.cutDate in *. clear - H. lia.
Qed.
Lemma limits Q : Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Proof. intro H. apply (proj1 (proj1 root_ok)). unfold lin3x03_mid.cutDate. clear - H. lia. Qed.
Lemma rooms Q : Q<=4*m+11 -> lin3h05_origin.roomAtO true N Q.
Proof. intro H. apply room_c. unfold lin3x03_mid.cutDate. clear - H. lia. Qed.
Lemma table : rowsT ka (S (S z)) c (lin3w48_c_y01g_num.scaleZ ka) (lM r) (idx (lU r)) (quo (lU r)) D (cutZ r-1) (lQ r)=true.
Proof. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 parts8))))))). Qed.
Let Qx := quo_range (lU r).
Let Ch := chain_ok N _ c m _ _ _ D _ _ V Qx table.
Let Nm := nums_ok N _ c m _ _ _ D _ _ ka7 V Qx table.
Let Sz := sizes_ok N _ c m _ _ _ D _ _ V Qx table.
Let Ti := ties_ok N _ c m _ _ _ D _ _ V Qx table.
Definition growN : nat := 4*m+14.
Lemma grow_z : Z.of_nat growN=(cutZ r-1)%Z.
Proof. pose proof cut_z as W. unfold growN,lin3x03_mid.cutDate in *. clear - W. lia. Qed.
Lemma late : growN<S QL.
Proof. pose proof (proj1 room_s) as H. unfold startN,growN in *. clear - H. lia. Qed.
Let Gz := growth_ok N _ c m _ _ _ D _ _ V Qx table growN QL grow_z last_z.
Local Notation all := (allRows N (S (S z)) m h2x q2 (HfOf D) (qfOf D)).
Local Notation fs := (allFronts (S (S z)) q2 c (qfOf D)).
Definition orbit_t := lin3ex6u_y01h_orbit.orbit_all N _ m h2x q2 c _ _ K ka_z Lf limits rooms Ch Nm Sz Ti.
Definition shape_t := shape_all N _ m h2x q2 c _ _ Ch Ti.
Lemma count_t : length all=3+S z. Proof. rewrite count_all. reflexivity. Qed.
Definition grow_t := grow_all N _ m h2x q2 c _ _ K ka_z Ch growN QL late Gz.
Definition rows_t f0 := rows_all N _ m h2x q2 c _ _ K ka_z Lf limits Ch Nm Sz Ti growN QL late Gz f0.
Lemma last_t f0 : List.last fs f0=(F1,3).
Proof. rewrite last_all. rewrite (front_ok N _ c _ _ _ D _ _ Qx table). reflexivity. Qed.
Lemma grow_two d x P mm u : dP d=P -> S (S u)<mm -> rowGrow d x (S (S u)) mm+(P+4)<=rowGrow d x u mm.
Proof.
 intros E H. assert (Hh:S (S u)/2=S (u/2)) by (change (S (S u)) with (1*2+u);rewrite Nat.div_add_l by discriminate;reflexivity).
 unfold lin3f27_link.rowGrow. rewrite E,Hh. generalize (u/2). intro h.
 remember (mm-S (S u)) as t eqn:Et. destruct t as [|t];[exfalso;clear - H Et;lia|].
 replace (mm-u) with (S (S (S t))) by (clear - H Et;lia). cbn [lin3e716_iter.savedCount].
 replace (u+S (S t)) with (S (S u)+t) by (clear;lia).
 generalize (lin3e659_bound.wideMarker d x (S (S u)+t)). intro w.
 replace (S (S (S t))*(P+3)) with (S t*(P+3)+(P+3)+(P+3)) by (cbn [Nat.mul];generalize (t*(P+3));clear;intro;lia).
 generalize (S t*(P+3)). clear. intro. lia.
Qed.
Lemma grow_s : rowsGrow all+(rowGrow (d0 N) (r0 N) (4*m+16) (S QL)+(upperP ka+4))<=8*dP (lin3e584_row.profile ka (S (S z))).
Proof.
 pose proof (grow_two (d0 N) (r0 N) (upperP ka) (S QL) growN eq_refl) as G. unfold growN in G.
 replace (S (S (4*m+14))) with (4*m+16) in G by (clear;lia).
 specialize (G ltac:(pose proof (proj1 room_s) as H;unfold startN in H;clear - H;lia)).
 refine (Nat.le_trans _ _ _ _ grow_t). apply Nat.add_le_mono_l. exact G.
Qed.
Lemma class_low : level (S (S (S z)))=z+7. Proof. unfold level. clear. lia. Qed.
Lemma mod_low : level (S (S (S z))) mod 4=0.
Proof.
 pose proof (proj1 (proj2 (proj2 (proj1 class_ok)))) as H. change (level N) with (S (level (S (S (S z))))) in H. revert H. generalize (level (S (S (S z)))). clear. intros k H.
 pose proof (Nat.div_mod_eq (S k) 4) as E. rewrite H in E. replace k with (S k/4*4) by (clear - E;lia). apply Nat.Div0.mod_mul.
Qed.
Let M1 : 1000+4*ka<=m := proj1 (proj2 (proj2 (proj2 (proj1 class_ok)))).
Lemma low1 : level N<=16*m+43. Proof. pose proof K as A. pose proof M1 as B. clear - A B. lia. Qed.
Lemma low2 : 2*(8*level N+64)<=4*m+11. Proof. pose proof K as A. pose proof M1 as B. clear - A B. lia. Qed.
Lemma low3 : (Z.of_nat z+17<=Z.of_nat z+17)%Z. Proof. pose proof cap_t as A. rewrite ka_z in A. clear - A. lia. Qed.
Section Steps.
Variables src dst0 : Q*tape.
Hypothesis Start : c0 -[tm]->+ src.
Hypothesis Run : src -[tm]->+ dst0.
Hypothesis En : lineEntry (S (S (S z))) z dst0.
Local Notation Goal := (exists dst,src -[tm]->+ dst /\ nextAt N (S (S z)) false (Wk (S N) (S (S z))) dst).
Lemma low2d : 2*(8*level N+64)<=4*m+12. Proof. pose proof low2 as B. clear - B. lia. Qed.
Theorem core_short fr0 qe :
 lin3xs6_z_x07_site.passF N (fun FbN=>lin3e395_band.initial_width (S N) FbN) fr0 qe -> qeShort N<=qe<=qeShort N+8 -> Goal.
Proof.
 intros Pa Near. destruct En as (lowa & lowb & hh & rc & cb & Out & Hand). destruct root_ok as (RD & Ba).
 pose proof (lin3w48_c_y01g_num.full_ok N (S z) startN (lQ r) (cutZ r+1) last_z start_z (proj1 (proj2 (proj2 parts8)))) as Sf.
 exact (lin3ya0_z_exeb_sstep.line_from_short lowa lowb (S (S z)) z m _ hh rc cb fr0 qe _ _ _ _ _ _ _ all fs 3 src dst0 class_low (proj1 (proj1 class_ok)) low3 mod_low K
   Lf low1 low2d RD Ba room_c Pa Near zero_t Sf orbit_t shape_t count_t (rows_t FV) (last_t _) grow_s Start Run Out Hand).
Qed.
End Steps.
End Level.
Theorem short_level N r (src dst0:Q*tape) : shortLineT N r=true -> c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lineEntry (N-1) (N-4) dst0 ->
 exists dst,src -[tm]->+ dst /\ nextAt N (N-2) false (Wk (S N) (N-2)) dst.
Proof.
 intros H Start Run En. unfold shortLineT in H. destruct (lS r);try discriminate H. apply lazy_and in H. destruct H as (B & T).
 assert (N5:5<=N) by (unfold shortBase,classT in T;repeat rewrite lazy_and in T;apply Nat.leb_le;tauto).
 assert (E:exists z,N=S (S (S (S z)))) by (exists (N-4);clear - N5;lia). destruct E as (z & E). subst N. cbn [Nat.sub] in *. rewrite Nat.sub_0_r in En.
 pose proof (turn_t z r T) as Tu. destruct (proj1 (class_ok z r T)) as (_ & (K9 & _) & K41 & _).
 assert (K7:7<=level (S (S (S (S z))))) by exact (Nat.le_trans _ _ _ (le_S _ _ (le_S _ _ (le_n 7))) K9).
 pose proof B as F. unfold lin3ya0_z_w48_c_y01g_num.fullT in F. repeat rewrite lazy_and in F. pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 F))) as Ga.
 exact (core_short z r T src dst0 Start Run En _ _ (lin3xs6_z_x28_full.pass_fullF _ K41 K9 Ga (lin3ya0_z_w48_c_y01g_num.fullb_ok _ _ K9 Tu B)) (lin3x31_line.qe_near _)).
Qed.
Definition shortLineF (N:nat) (r:LineLevel) : bool :=
 match lS r with MergeFull => lin3ya0_z_w48_c_y01g_num.fullT (level N) (lQ r) &&& shortBase N r
  (lin3ya0_z_ex6u_fast.rowsF (level N) (N-2) (indexC r) (lin3w48_c_y01g_num.scaleZ (level N)) (lM r) (idx (lU r)) (quo (lU r)) (datesZ (N-2) (lCut r)) (cutZ r-1) (lQ r)) | _ => false end.
Theorem short_eq N r : shortLineF N r=shortLineT N r.
Proof. unfold shortLineF,shortLineT,rowsS. rewrite lin3ya0_z_ex6u_fast.rows_l. reflexivity. Qed.
End WidthS.
