From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e259_index lin3e456_mar lin3e504_hist lin3e573_order lin3e584_row lin3e594_prefix lin3e659_bound lin3e668_law lin3e669_align lin3e669_origin lin3e671_law lin3e675_zero lin3e678_scale lin3e696_law lin3e696_room lin3e699_guard lin3e705_end lin3e712_rest lin3e714_train lin3e716_iter lin3e716_seed lin3e720_land lin3e725_tag lin3e772_index lin3e773_lower lin3e786_switch lin3e787_pair lin3e787_shift lin3e787_visit lin3e83_law lin3e9_unit lin3ex4_pass lin3f01_enter lin3f01_trail lin3f10_guard lin3f27_fold lin3f27_link lin3i09_trail lin3i22_rear lin3i42_link lin3i48_shape lin3i49_form lin3v05_end lin3v08_fold lin3v10_fold lin3v13_link lin3v14_face lin3v18_facew lin3w03_size lin3w22_mid lin3w23_marker lin3w43_face lin3w43_root lin3w43_step lin3w48_c_w12_level lin3w48_c_w13_fold lin3w48_c_w16_fold lin3w48_c_w17_rest lin3w54_face lin3x05_cross lin3x05_guard lin3x05_last lin3x05_pass lin3x05_shape lin3x47_step lin3xh1_contact lin3xh1_guard.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e41_tow lin3e504_hist lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e695_law lin3e696_last lin3e696_law lin3e699_guard lin3e714_train lin3e716_iter lin3e720_land lin3e786_test lin3e83_law lin3ex4_pass lin3f27_fold lin3f27_link lin3i08_join lin3i22_rear lin3i42_link lin3i48_level lin3i48_shape lin3i49_form lin3r_rules lin3v05_end lin3v08_fold lin3v10_fold lin3v10_gen lin3v14_cross lin3v14_face lin3v15_empty lin3v15_faceg lin3v15_last lin3v18_facew lin3w03_size lin3w11_size lin3w12_guards lin3w22_mid lin3w23_marker lin3w35_face lin3w43_face lin3w43_step lin3w48_c_w12_level lin3w48_c_w13_fold lin3w48_c_w16_fold lin3w48_c_w17_rest lin3w48_c_w18_low lin3w48_c_w18_pinch lin3w48_c_w24_two lin3w48_c_w29_pinch lin3w48_c_w35_fold lin3w48_c_w43_level lin3w54_face lin3w54_wlevel lin3x05_case lin3x05_cross lin3x05_shape lin3x47_root lin3x47_step.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e670_initial lin3e695_law lin3e696_last lin3e696_law.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e699_guard lin3e696_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place lin3e83_law.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e716_iter.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation profile := lin3e584_row.profile.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation levelT := lin3w48_c_w12_level.levelT.
Local Notation fronts := lin3w48_c_w12_level.fronts.
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Local Notation restT := lin3w48_c_w17_rest.restT.
Local Notation rowFs := lin3w48_c_w13_fold.rowFs.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Wk := lin3v05_end.Wk.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation F1 := lin3f27_link.F1.
Local Notation uT := lin3v08_fold.uT.
Local Notation rowsE := lin3w54_face.rowsE.
Local Open Scope nat_scope.
From L3 Require Import lin3e35_kap lin3e705_end.
Local Open Scope nat_scope.
Local Notation slots := lin3e720_land.slots.
Local Notation shapeF := lin3v14_face.shapeF.
Local Notation capF := lin3v14_face.capF.
Local Notation secondOcc := lin3x05_pass.secondOcc.
Local Notation rowsW := lin3v18_facew.rowsW.
Local Transparent lin3e675_zero.fitsRow.
(* lin3xh1_root (written by work/lin3xh1/mkroot.py): ROOT CLASS High to 330 (charge 8X+3P+12 <= A <= 22X, X = 4^P; the root's date 1 mod 4; row two Paid): the guard, the rows and the level step after
   lin3w43_one.high_one for every stop whose reading lin3ex4_pass.both holds.  Level a variable.  lin3ex4_root.occ_high asks A <= 16X. *)
Theorem facts_w k : 7<=k -> rootDate k mod 4=1 -> lin3xh1_contact.highW k ->
 lin3w43_root.highPrice k (rootDate k) /\ (lin3x05_guard.contact k<=lin3e9_unit.AP (dP (lowD k 3)))%Z /\ (2*lin3x05_guard.contact k<=11*4^Z.of_nat (upperP k))%Z.
Proof.
 intros K M [Lo Hi]. pose proof (proj1 (lin3e669_origin.bottom_ready k K)) as V.
 assert (Odd:rootDate k mod 2=1).
 { clear - M. pose proof (Nat.div_mod_eq (rootDate k) 4). pose proof (Nat.div_mod_eq (rootDate k) 2). pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia)). lia. }
 pose proof (proj1 (proj2 V)) as Reg.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (dP (lowD k 3))) ltac:(lia) ltac:(lia)) as Pw.
 assert (X0:(0<=lin3x05_guard.contact k)%Z).
 { pose proof (lin3w22_mid.upper_big k K) as G. change (upperP k) with (dP (lowD k 3)) in G. change (2^20)%Z with 1048576%Z in G. unfold lin3e772_index.chargeAt in Lo. clear - Lo G. lia. }
 assert (Pr:lin3e773_lower.retryPrice (lowD k 3) (lin3x05_guard.contact k)).
 { split;[exact X0|]. right. cbv zeta. split;[exact Lo|]. clear - Hi Pw. lia. }
 split;[exact (conj Odd Pr)|]. split;[exact (proj1 (lin3e773_lower.retry_limits _ _ Reg Pr))|].
 change (upperP k) with (dP (lowD k 3)). unfold lin3e772_index.chargeAt in Hi. clear - Hi. lia.
Qed.
Theorem guard_w k (fr:lin3f27_link.front) lo hi :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 7<=k -> C mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (dP d))%Z -> (2*lin3x05_guard.contact k<=11*4^Z.of_nat (upperP k))%Z -> 2*(8*k+64)<=C ->
 0<wideMarker d r q -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r (S C) (S q)+3<=lin3e714_train.limit (dP d) ->
 S C<q /\ markerAt 2 (S C)<=S C/2+1 /\
 lin3v13_link.rowGuardV 9 d r (S C) (markerAt 2 (S C)) (S q) (slots k (S C)) (fr,3) lo hi /\
 (C mod 4=1 /\ lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))=(lin3f27_link.F1,3) \/
  C mod 4=3 /\ lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))=(lin3f27_link.FE,3)).
Proof.
 intros C d r q K Odd XA X4 Big Lq Nf Lo Hi.
 destruct (lin3xh1_guard.slots_w k K ltac:(fold C;lia) Odd X4) as [Bg Fr].
 destruct (lin3x05_guard.occ_layers k K Lq Odd XA) as (Cq & Sw). fold C d r q in Cq,Sw.
 split;[exact Cq|]. split;[exact (lin3v10_fold.marker_half (S C))|]. split;[|exact Fr].
 assert (Et:S q-S C=S (q-S C)) by lia.
 unfold lin3v13_link.rowGuardV. cbv zeta. rewrite Et.
 assert (Sv:lin3e716_iter.savedCount d r (S C) (markerAt 2 (S C)) (S (q-S C))=wideMarker d r q).
 { unfold lin3e716_iter.savedCount. replace (S C+(q-S C)) with q by lia. reflexivity. }
 rewrite Sv.
 split;[unfold lin3f10_guard.rOK;lia|]. split;[unfold lin3f10_guard.rOK;lia|].
 split;[exact (proj1 (lin3i09_trail.root_row_ok k C K Big))|].
 split;[intros _;exact (lin3i09_trail.root_row_ok k (S C) K ltac:(lia))|].
 split;[exact Sw|].
 split;[exact (lin3e725_tag.emitted_tags d r q (lin3i49_form.plain_root k K))|].
 split;[destruct (wideMarker d r q);[exact I|destruct fr;[exact I|exact I|congruence]]|].
 assert (Ag:lin3i42_link.gapsG (fr,3) (wideMarker d r q)=(fr,3)).
 { destruct (wideMarker d r q);[reflexivity|]. destruct fr;[reflexivity|reflexivity|congruence]. }
 split;[intros _;rewrite Ag;split;[reflexivity|exact Nf]|].
 split;[exact Bg|]. split;[exact Lo|exact Hi].
Qed.
Definition occRootW k : Prop :=
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let q:=lastTurn k in
 rootDate k mod 2=1 /\ (lin3x05_guard.contact k<=lin3e9_unit.AP (dP d))%Z /\ (2*lin3x05_guard.contact k<=11*4^Z.of_nat (upperP k))%Z /\ 2*(8*k+64)<=rootDate k /\ 0<wideMarker d r q /\
 lin3e786_switch.secondToll k=true.
Theorem guards_w n z (fr:lin3f27_link.front) qe lo hi HI fs :
 let k:=level n in let C:=S (rootDate k) in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 7<=k -> rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (dP d))%Z -> (2*lin3x05_guard.contact k<=11*4^Z.of_nat (upperP k))%Z -> 2*(8*k+64)<=rootDate k ->
 0<wideMarker d r q -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo+2*(3+z)+1 -> hi+lin3f27_link.rowGrow d r C (S q)+3<=lin3e714_train.limit (dP d) ->
 lin3x05_last.rowsO n z (lin3i42_link.botG (lin3f27_link.FE,3) (slots k C)) qe lo hi HI (lin3f27_link.rowGrow d r C (S q)) fs ->
 lin3v18_facew.guardsFW n z fr qe C (slots k C) (S q) (mk2 C) (secondOcc k) lo hi HI fs.
Proof.
 intros k C q d r K Odd XA X4 Big Lq Nf Lo Hi (Ok & Sum & Win & Fl).
 destruct (guard_w k fr _ hi K Odd XA X4 Big Lq Nf Lo Hi) as (Cq & Hh & G & _).
 unfold lin3v18_facew.guardsFW. cbv zeta. fold k C q d r.
 split;[lia|]. split;[exact Hh|]. split;[exact Nf|].
 split;[exact G|]. split;[exact Ok|]. split;[exact Sum|]. split;[exact Win|exact Fl].
Qed.
Theorem occ_step_w n0 z M fr qe v (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3x05_pass.lastPassO n M fr qe -> fr<>lin3f27_link.FV -> occRootW k ->
 lin3w43_face.entryA n z -> shapeF n z -> lin3x05_cross.occRows n z qe lo hi HI fs ->
 lin3v08_fold.uT n<=v+2 -> v<=lin3v08_fold.uT n+2 ->
 v*(PK k+3)+2*q+7<=qe -> qe<=v*(PK k+3)+2*q+16*(PK k+3)+40 ->
 capF n (S z) M ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q Ek Z1 Zc LP Nf (Odd & XA & X4 & Big & Lq & Toll) Ew Sh (Lo & Hi & Rw) V1 V2 QL QH Cap Start Nx.
 pose proof (guards_w n z fr qe lo hi HI fs ltac:(fold k;lia) Odd XA X4 Big Lq Nf Lo Hi Rw) as Gd.
 exact (lin3w43_step.step_from_guards n0 z M fr qe v src lo hi HI fs Ek Z1 Zc LP Toll Ew Sh Gd V1 V2 QL QH Cap Start Nx).
Qed.
Theorem rows_w n z X F U2 U3 U4 us qe h :
 let k:=level n in let q:=lastTurn k in let u:=turnsLeft (S n) h in
 7<=k -> k=z+7 -> rootDate k mod 4=1 -> (2*lin3x05_guard.contact k<=11*4^Z.of_nat (upperP k))%Z ->
 pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true ->
 lin3w48_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 18+4*q<=h<=18+4*q+4 -> PK k+3+u*(PK k+3)<=qe -> qe<=lin3e456_mar.sweep_size (S n)+4*PK k+11+u*(PK k+3)+2*q+20 ->
 lin3x05_cross.occRows n z qe (qe-(2*(3+z)+1)) qe
  (qe+lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) (S (rootDate k)) (S q)+lin3f27_fold.rowsGrow (rowsW k z (secondOcc k))) (lin3w48_c_w13_fold.rowFs U2 U3 U4 us z).
Proof.
 intros k q u K Kz M1 Band EX EF T Fl Hh Q1 Q2.
 destruct (lin3w48_c_w16_fold.occ_sizes n z qe h Kz Hh Q1 Q2) as (S1 & S2 & S3 & _). fold k in S1,S2,S3. fold q in S1,S2,S3.
 pose proof (lin3w03_size.root_floor k z) as Rf.
 assert (C12:12<=rootDate k).
 { pose proof (lin3x05_shape.root_big n z Kz) as Bg. fold k in Bg. clear - Bg;lia. }
 assert (Fr:lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S (rootDate k)))=(lin3f27_link.F1,3)).
 { destruct (lin3xh1_guard.slots_w k K C12 ltac:(clear - M1;pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia) Band) as (_ & [(_ & A)|(M3 & _)]);[exact A|].
   exfalso. clear - M1 M3. lia. }
 assert (So:secondOcc k=lin3i48_shape.secondRow k) by (apply (lin3x05_pass.second_ordinary k C12);clear - M1;lia).
 unfold lin3x05_cross.occRows. cbv zeta. fold k. fold q.
 change (dP (lowD k 3)) with (upperP k).
 split;[|split;[exact S3|]].
 { revert S1 Rf. clear. generalize (dP (profile k (S z))) (Pnx (upperP k)). intros. lia. }
 rewrite Fr. unfold lin3x05_last.rowsO. cbv zeta. fold k.
 split;[|split;[apply le_n|split;[clear - S1;lia|]]].
 - apply (lin3w03_size.all_okL2 (rowsW k z (secondOcc k)) (lin3w48_c_w13_fold.rowFs U2 U3 U4 us z) 10%Z (Pnx (upperP k)) (lin3f27_link.F1,3)).
   + rewrite So,lin3v18_facew.rowsW_old. exact (lin3w48_c_w12_level.level_rows k z X F U2 U3 U4 us K Kz EX EF T lin3f27_link.F1).
   + rewrite lin3v18_facew.rowsW_len,(lin3i48_shape.scale_top k z). clear - S1. lia.
   + clear - S2. lia.
 - exact (lin3w48_c_w13_fold.last_front U2 U3 U4 us z _ Fl).
Qed.
Section Root.
Variables (n0 z:nat) (src:Q*tape) (X F U2 U3 U4:Z) (us:list Z) (M:Z) (fr:lin3f27_link.front) (qe h:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Zb : (Z.of_nat z+16<=1073741824)%Z.
Hypothesis P64 : (64<=pK k)%Z.
Hypothesis Big : 2*(8*k+64)<=C.
Hypothesis EX : pK k=X.
Hypothesis EF : Z.of_nat (finalK k)=F.
Hypothesis Fl : fronts U4 us z=F1.
Hypothesis LP : lin3ex4_pass.both n M fr qe.
Hypothesis Sz : lin3ex4_pass.sizeP n z M fr qe h.
Hypothesis Start : c0 -[tm]->+ src.
Hypothesis Nx : nextAt n0 z false (Wk n z) src.
Definition stepG : Prop := exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Lemma K7 : 7<=k. Proof. clear - Kz. lia. Qed.
Lemma markQ : 0<wideMarker (lowD k 3) (lin3e504_hist.due k 0) q. Proof. exact (lin3w23_marker.last_marker k K7 P64). Qed.
Theorem occ_w : C mod 4=1 -> lin3xh1_contact.highW k -> levelT k z X F U2 U3 U4 us=true -> stepG.
Proof.
 intros M1 Band T. destruct Sz as (Nf & Hh & (W1 & W2) & (V1 & V2) & (Q1 & Q2) & Cap).
 destruct (lin3w48_c_w12_level.row2 k z X F U2 U3 U4 us K7 Kz EX EF T) as (_ & Tl & Ok & _).
 destruct (facts_w k K7 M1 Band) as (Pr & XA & X4).
 exact (occ_step_w n0 z M fr qe _ src _ _ _ _ Kz Z1 Zb (proj2 LP) Nf (conj (proj1 Pr) (conj XA (conj X4 (conj Big (conj markQ Tl)))))
  (conj (lin3w48_c_w12_level.level_entry k z X F U2 U3 U4 us K7 Kz EX EF T) (conj Ok (lin3w43_face.enter_high n K7 M1 Pr)))
  (lin3w48_c_w12_level.shape_of n z X F U2 U3 U4 us K7 Kz EX EF T) (rows_w n z X F U2 U3 U4 us qe h K7 Kz M1 X4 EX EF T Fl Hh W1 W2) V1 V2 Q1 Q2 Cap Start Nx).
Qed.
End Root.
