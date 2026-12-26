From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e504_hist lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e690_price lin3e695_law lin3e699_guard lin3e705_end lin3e714_train lin3e716_iter lin3e720_land lin3e756_wide lin3e769_width lin3e785_join lin3e786_switch lin3e787_site lin3f27_fold lin3f27_link lin3f49_tail lin3i08_join lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3i21_kind lin3i22_rear lin3i42_link lin3i42_low lin3i44_tape lin3i48_level lin3i48_shape lin3r_rules lin3v05_band lin3v05_end lin3v05_front lin3v06_grow lin3v08_fold lin3v10_fold lin3v11_rear lin3v11_tielevel lin3v13_link lin3v13_scan lin3v14_face lin3v15_empty lin3v15_faceg lin3v15_root lin3v18_second.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e670_initial lin3e695_law.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e35_kap lin3e705_end lin3e787_site.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e787_site lin3e716_iter.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation gfront := lin3i42_link.gfront.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation lastPass := lin3v15_faceg.lastPass.
Local Notation secondLow := lin3v18_second.secondLow.
Definition rowsW k z (w2:lin3f27_fold.rowD) : list lin3f27_fold.rowD :=
 w2::lin3i48_shape.thirdRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z.
Lemma rowsW_len k z w2 : length (rowsW k z w2)=3+z.
Proof. unfold rowsW. cbn [length]. rewrite lin3i48_shape.above_len. reflexivity. Qed.
Lemma rowsW_old k z : rowsW k z (lin3i48_shape.secondRow k)=lin3i48_shape.rowsOf k z.
Proof. reflexivity. Qed.
Definition stopPassW n z (M:Z) (fr:lin3f27_link.front) (qe u0:nat) (sv:lin3e257_budget.fields) (mm h:nat)
  (w2:lin3f27_fold.rowD) : Prop :=
 let k:=level n in let T:=dP (profile k (S z)) in
 forall U w (R:list run) (c:Q*tape),siteAt n U c ->
  U=lin3f27_fold.rowsRuns (lin3i48_shape.thirdRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z) (runsZ T w R) ->
  exists mid,c -[tm]->+ mid /\
   lin3v15_faceg.passedG n M fr qe u0 sv mm h (lin3f27_fold.rowsRuns (rowsW k z w2) (runsZ T w R)) mid.
Definition guardsFW n z (fr:lin3f27_link.front) (qe u0:nat) (sv:lin3e257_budget.fields) (mm h:nat)
  (w2:lin3f27_fold.rowD) (lo hi HI:nat) (fs:list gfront) : Prop :=
 let k:=level n in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 let f1:=lin3i42_link.botG (lin3f27_link.FE,3) sv in
 u0<mm /\ h<=u0/2+1 /\ fr<>lin3f27_link.FV /\
 lin3v13_link.rowGuardV 9%Z d r u0 h mm sv (fr,3) (lo+2*(3+z)+1) hi /\
 lin3v11_tielevel.okL2 10%Z (Pnx (upperP k)) f1 lo HI (rowsW k z w2) fs /\
 hi+lin3f27_link.rowGrow d r u0 mm+lin3f27_fold.rowsGrow (rowsW k z w2)<=HI /\
 lo+2*(3+z)+1<=qe<=hi /\
 fst (List.last fs f1)=lin3f27_link.F1.
Definition winFW n z (qe u0:nat) (sv:lin3e257_budget.fields) (mm:nat) (w2:lin3f27_fold.rowD) (q':nat) : Prop :=
 let k:=level n in let ws:=(lowD k 3,lin3e504_hist.due k 0,u0,mm,sv)::rowsW k z w2 in
 qe+lin3i42_low.rowsLowG ws<=q'+2*(3+z)+1 /\ q'<=qe+lin3f27_fold.rowsGrow ws.
Definition frontFW n z (qe u0:nat) (sv:lin3e257_budget.fields) (mm:nat) (w2:lin3f27_fold.rowD) : Prop :=
 let k:=level n in let T:=dP (profile k (S z)) in
 forall q',winFW n z qe u0 sv mm w2 q' -> 2*T<=q'<=16*T.
Theorem route_topW n z M fr qe u0 sv mm h w2 w (R:list run) (mid:Q*tape) lo hi HI fs :
 let m:=S n in let k:=level n in let T:=dP (profile k (S z)) in
 guardsFW n z fr qe u0 sv mm h w2 lo hi HI fs ->
 lin3v15_faceg.passedG n M fr qe u0 sv mm h (lin3f27_fold.rowsRuns (rowsW k z w2) (runsZ T w R)) mid ->
 exists dst q' b,mid -[tm]->* dst /\ winFW n z qe u0 sv mm w2 q' /\
  lin3i44_tape.atGM M m (13+Z.of_nat z) T (lin3f27_link.F1,b) q' (runsZ T w R) dst.
Proof.
 intros m k T (Cm & Hh & Nf & G1 & Ok & Hi & Qw & Fl) At.
 unfold lin3v15_faceg.passedG in At. cbv zeta in At. fold m k in At,Cm,Hh,G1,Ok,Hi,Qw,Fl.
 set (ws:=rowsW k z w2) in *.
 assert (Len:length ws=3+z) by (apply rowsW_len).
 destruct (lin3v11_tielevel.okL2_ok ws fs _ _ _ lo
   (hi+lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) u0 mm) HI Ok ltac:(lia)) as (Rest & Fr).
 rewrite <-Len in G1,Qw.
 change (upperP k) with (upperP (S m+2)) in At,Rest.
 destruct (lin3v13_link.met_front_rowsV2 M m fr qe _ _ _ h mm _ ws lo hi (runsZ T w R) mid (lin3i08_join.root_scale k)
   Cm Hh Nf G1 Rest Qw At) as (dst & q' & Go & B1 & B2 & B3 & End).
 rewrite Fr in End.
 destruct (List.last fs _) as [ff bb] eqn:El. cbn [fst] in Fl. subst ff.
 rewrite Len in End,B3. change (upperP (S m+2)) with (upperP k) in End.
 rewrite lin3i48_shape.scale_top in End. fold T in End.
 replace (10+Z.of_nat (3+z))%Z with (13+Z.of_nat z)%Z in End by lia.
 exists dst,q',bb. split;[exact Go|]. split;[|exact End].
 unfold winFW. cbv zeta. fold k ws. split;[exact B3|exact B2].
Qed.
Theorem face_nextW n z M fr qe u0 sv mm h w2 (t:bool) u r0 U (R:list run) (c:Q*tape) lo hi HI fs :
 let k:=level n in
 k=z+7 -> 4<=n -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3v14_face.shapeF n z -> stopPassW n z M fr qe u0 sv mm h w2 -> guardsFW n z fr qe u0 sv mm h w2 lo hi HI fs -> frontFW n z qe u0 sv mm w2 ->
 lin3v14_face.capF n (S z) M ->
 Wk n z t u -> c0 -[tm]->+ c -> siteAt n U c ->
 lin3e785_join.entryInfo k t u z Inner (lin3f49_tail.savedV t u r0 k z) R U ->
 exists dst,c -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros k Ek N4 Z1 Zc (X & T3 & F4 & Ab) Pass Gd Fr Cap Bi Start Site Info.
 destruct (lin3i48_shape.info_shape k t u r0 z R U Ek X T3 F4 Ab Info) as (w & Full & St & EU).
 destruct (Pass U w R c Site EU) as (mid & Run & Pa).
 destruct (route_topW n z M fr qe u0 sv mm h w2 w R mid lo hi HI fs Gd Pa) as (e & q' & b & Go & Wq & At).
 pose proof (Fr q' Wq) as Q. cbv zeta in Q.
 destruct (lin3v14_face.top_any n z q' Ek Zc Q) as (Q1 & Q2 & Uq & Room).
 pose proof (progress_evstep_trans _ _ _ _ Run Go) as Run1.
 destruct (lin3v11_rear.top_nextA (13+Z.of_nat z) M n z (jxOf n) (S z) (Wk (S n) (S z)) t u r0 w R q' b e Ek N4 ltac:(lia)
   Full St Q1 Q2 Uq Room (lin3v05_end.ice_exp n ltac:(lia)) (lin3v14_face.end_any n z q' t u r0 Ek Z1 Q Bi) Cap
   (progress_trans _ _ _ _ Start Run1) At) as (dst & Run2 & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Run1 Run2)|exact Nx].
Qed.
Theorem face_next_iceW n z M fr qe u0 sv mm h w2 u r0 U (R:list run) (c:Q*tape) lo hi HI fs :
 let k:=level n in
 k=z+7 -> 4<=n -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3v14_face.shapeF n z -> stopPassW n z M fr qe u0 sv mm h w2 -> guardsFW n z fr qe u0 sv mm h w2 lo hi HI fs -> frontFW n z qe u0 sv mm w2 ->
 lin3v14_face.capF n (S z) M ->
 lin3e690_price.affordable k z true u -> c0 -[tm]->+ c -> siteAt n U c ->
 lin3i14_e785_join.entryInfo k true u z Inner (lin3i14_f49_tail.savedV true u r0 k z) R U ->
 exists dst,c -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros k Ek N4 Z1 Zc (X & T3 & F4 & Ab) Pass Gd Fr Cap Af Start Site Info.
 destruct (lin3i48_level.info_shape_ice k u r0 z R U Ek X T3 F4 Ab Info) as (w & Full & St & EU).
 destruct (Pass U w R c Site EU) as (mid & Run & Pa).
 destruct (route_topW n z M fr qe u0 sv mm h w2 w R mid lo hi HI fs Gd Pa) as (e & q' & b & Go & Wq & At).
 pose proof (Fr q' Wq) as Q. cbv zeta in Q.
 destruct (lin3v14_face.top_any n z q' Ek Zc Q) as (Q1 & Q2 & Uq & Room).
 pose proof (progress_evstep_trans _ _ _ _ Run Go) as Run1.
 assert (U1:1<=u).
 { unfold lin3e690_price.affordable,lin3e690_price.lowAt in Af. clear - Af. lia. }
 destruct (lin3i21_kind.ice_rear_any u r0 k z R U1 Ek St) as (p & Wp & Sf).
 destruct (lin3v11_rear.top_next_regularA (13+Z.of_nat z) M n z (S z) (Wk (S n) (S z)) w R q' b e Ek ltac:(lia)
   Full Q1 Q2 Uq Room (lin3v14_face.end_ice_any n z q' u p R Ek Z1 Q Af Wp Sf) Cap
   (progress_trans _ _ _ _ Start Run1) At) as (dst & Run2 & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Run1 Run2)|exact Nx].
Qed.
Theorem face_stepW n0 z M fr qe u0 sv mm h w2 (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in
 k=z+7 -> 4<=n -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3i48_level.entryW n z -> lin3v14_face.shapeF n z ->
 stopPassW n z M fr qe u0 sv mm h w2 -> guardsFW n z fr qe u0 sv mm h w2 lo hi HI fs -> frontFW n z qe u0 sv mm w2 -> lin3v14_face.capF n (S z) M ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k Ek N4 Z1 Zc (EP & S2 & RC) Sh Pass Gd Fr Cap Start Nx.
 destruct Nx as [(b & v & T & I & Bv & _ & W)|(u & gd & _ & W)].
 - assert (Zo:lin3e769_width.outputRoute z false=Inner).
   { unfold lin3e769_width.outputRoute. destruct z as [|z'];[lia|reflexivity]. }
   rewrite Zo in W.
   destruct (lin3f49_tail.entry_to_site_v n b v _ _ z Inner src W EP S2 RC)
     as (c & R & U & site & mid & root & edge & _ & _ & _ & _ & Tail & Data & _ & _ & _ & _ & _ & Site & Reach).
   destruct (face_nextW n z M fr qe u0 sv mm h w2 b v _ U R edge lo hi HI fs Ek N4 Z1 Zc Sh Pass Gd Fr Cap Bv
     (progress_trans _ _ _ _ Start Reach) Site Data) as (dst & Run & Nx).
   exists dst. split;[exact (progress_trans _ _ _ _ Reach Run)|exact Nx].
 - assert (EP':lin3i14_e785_join.entryPrices k z Inner) by exact EP.
   destruct (lin3i14_f49_tail.entry_to_site_v n true u _ _ z Inner src W EP' S2 RC)
     as (c & R & U & site & mid & root & edge & _ & _ & _ & _ & Tail & Data & _ & _ & _ & _ & _ & Site & Reach).
   assert (Af:lin3e690_price.affordable k z true u).
   { destruct W as (_ & Bd'). cbn [lin3i14_e756_wide.band] in Bd'. exact (proj1 (proj2 (proj2 Bd'))). }
   destruct (face_next_iceW n z M fr qe u0 sv mm h w2 u _ U R edge lo hi HI fs Ek N4 Z1 Zc Sh Pass Gd Fr Cap Af
     (progress_trans _ _ _ _ Start Reach) Site Data) as (dst & Run & Nx).
   exists dst. split;[exact (progress_trans _ _ _ _ Reach Run)|exact Nx].
Qed.
Definition rootFL n : Prop :=
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 lin3e695_law.rootFirst k C /\ C<=q /\ lin3e786_switch.secondToll k=false /\ lin3v18_second.lowOK k.
Theorem pass_first_low n z M fr qe :
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 7<=k -> rootFL n -> lastPass n M fr qe ->
 stopPassW n z M fr qe C (lin3e720_land.slots k C) (S q) (mk2 C) (secondLow k).
Proof.
 intros k q C K (First & Cq & Toll & Ok) LP. subst k q C.
 unfold stopPassW. cbv zeta. intros U w R c Site EU.
 pose proof (lin3v18_second.rear_rows_low (level n) U _ _ First Toll (lin3v18_second.horizon_final _ K) Ok EU) as Rear.
 cbv zeta in Rear.
 destruct (LP U c Site) as (mid & Run & At).
 exists mid. split;[exact Run|].
 unfold lin3v15_faceg.passedG. cbv zeta.
 replace (S (lastTurn (level n))-rootDate (level n)) with (S (lastTurn (level n)-rootDate (level n))) by lia.
 unfold rowsW. rewrite <-Rear.
 match goal with |- context[lin3e716_iter.savedCount ?d ?r ?C ?h (S (?q-?C))] =>
   replace (lin3e716_iter.savedCount d r C h (S (q-C))) with (wideMarker d r q)
     by (unfold lin3e716_iter.savedCount;replace (C+(q-C)) with q by lia;reflexivity) end.
 exact At.
Qed.
Definition rootEL n : Prop :=
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 lin3e670_initial.rootEmpty k C /\ S C<=q /\ lin3e786_switch.secondToll k=false /\ lin3v18_second.lowOK k.
Theorem pass_empty_low n z M fr qe :
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 7<=k -> rootEL n -> lastPass n M fr qe ->
 stopPassW n z M fr qe (S C) (lin3v15_empty.emptySlot k) (S q) (S (mk2 C)) (secondLow k).
Proof.
 intros k q C K (Em & Cq & Toll & Ok) LP. subst k q C.
 unfold stopPassW. cbv zeta. intros U w R c Site EU.
 pose proof (lin3v18_second.empty_rear_low (level n) U _ _ K Em Toll (lin3v18_second.horizon_final _ K) Ok EU) as Rear.
 cbv zeta in Rear.
 destruct (LP U c Site) as (mid & Run & At).
 exists mid. split;[exact Run|].
 unfold lin3v15_faceg.passedG. cbv zeta.
 replace (S (lastTurn (level n))-S (rootDate (level n))) with (S (lastTurn (level n)-S (rootDate (level n)))) by lia.
 unfold rowsW. rewrite <-Rear.
 match goal with |- context[lin3e716_iter.savedCount ?d ?r ?C ?h (S (?q-?C))] =>
   replace (lin3e716_iter.savedCount d r C h (S (q-C))) with (wideMarker d r q)
     by (unfold lin3e716_iter.savedCount;replace (C+(q-C)) with q by lia;reflexivity) end.
 exact At.
Qed.
Definition rowsGL n z (f1:gfront) (qe lo hi HI grow:nat) (fs:list gfront) : Prop :=
 let k:=level n in
 lin3v11_tielevel.okL2 10%Z (Pnx (upperP k)) f1 lo HI (rowsW k z (secondLow k)) fs /\
 hi+grow+lin3f27_fold.rowsGrow (rowsW k z (secondLow k))<=HI /\
 lo+2*(3+z)+1<=qe<=hi /\
 fst (List.last fs f1)=lin3f27_link.F1.
Theorem guards_first_low n z (fr:lin3f27_link.front) qe lo hi HI fs :
 let k:=level n in let C:=rootDate k in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 7<=k -> lin3e695_law.rootFirst k C -> 2*(8*k+64)<=C -> 0<wideMarker d r q -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo+2*(3+z)+1 -> hi+lin3f27_link.rowGrow d r C (S q)+3<=lin3e714_train.limit (dP d) ->
 rowsGL n z (lin3i42_link.botG (lin3f27_link.FE,3) (lin3e720_land.slots k C)) qe lo hi HI (lin3f27_link.rowGrow d r C (S q)) fs ->
 guardsFW n z fr qe C (lin3e720_land.slots k C) (S q) (mk2 C) (secondLow k) lo hi HI fs.
Proof.
 intros k C q d r K First Big Lq Nf Lo Hi (Ok & Sum & Win & Fl).
 destruct (lin3v15_root.root_guard_any k fr _ hi K First Big Lq Nf Lo Hi) as (Cq & G).
 unfold guardsFW. cbv zeta. fold k C q d r.
 split;[lia|]. split;[exact (lin3v10_fold.marker_half C)|]. split;[exact Nf|].
 split;[exact G|]. split;[exact Ok|]. split;[exact Sum|]. split;[exact Win|exact Fl].
Qed.
Theorem guards_empty_low n z (fr:lin3f27_link.front) qe lo hi HI fs :
 let k:=level n in let C:=rootDate k in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let sv:=lin3v15_empty.emptySlot k in
 7<=k -> lin3e670_initial.rootEmpty k C -> 2*(8*k+64)<=C -> 0<wideMarker d r q -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo+2*(3+z)+1 -> hi+lin3f27_link.rowGrow d r (S C) (S q)+3<=lin3e714_train.limit (dP d) ->
 rowsGL n z (lin3i42_link.botG (lin3f27_link.FE,3) sv) qe lo hi HI (lin3f27_link.rowGrow d r (S C) (S q)) fs ->
 guardsFW n z fr qe (S C) sv (S q) (S (mk2 C)) (secondLow k) lo hi HI fs.
Proof.
 intros k C q d r sv K Em Big Lq Nf Lo Hi (Ok & Sum & Win & Fl).
 destruct (lin3v15_empty.empty_guard k fr _ hi K Em Big Lq Nf Lo Hi) as (Cq & Hh & G & _).
 unfold guardsFW. cbv zeta. fold k C q d r sv.
 split;[lia|]. split;[exact Hh|]. split;[exact Nf|].
 split;[exact G|]. split;[exact Ok|]. split;[exact Sum|]. split;[exact Win|exact Fl].
Qed.
Theorem low_step n0 z M fr qe (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lastPass n M fr qe -> rootFL n ->
 lin3i48_level.entryW n z -> lin3v14_face.shapeF n z ->
 guardsFW n z fr qe C (lin3e720_land.slots k C) (S q) (mk2 C) (secondLow k) lo hi HI fs ->
 frontFW n z qe C (lin3e720_land.slots k C) (S q) (secondLow k) ->
 lin3v14_face.capF n (S z) M ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C Ek Z1 Zc LP Rt Ew Sh Gd Fr Cap Start Nx.
 assert (N4:4<=n) by (unfold k,level in Ek;lia).
 exact (face_stepW n0 z M fr qe C _ (S q) (mk2 C) (secondLow k) src lo hi HI fs Ek N4 Z1 Zc Ew Sh
   (pass_first_low n z M fr qe ltac:(fold k;lia) Rt LP) Gd Fr Cap Start Nx).
Qed.
Theorem low_empty_step n0 z M fr qe (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lastPass n M fr qe -> rootEL n ->
 lin3i48_level.entryW n z -> lin3v14_face.shapeF n z ->
 guardsFW n z fr qe (S C) (lin3v15_empty.emptySlot k) (S q) (S (mk2 C)) (secondLow k) lo hi HI fs ->
 frontFW n z qe (S C) (lin3v15_empty.emptySlot k) (S q) (secondLow k) ->
 lin3v14_face.capF n (S z) M ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C Ek Z1 Zc LP Rt Ew Sh Gd Fr Cap Start Nx.
 assert (N4:4<=n) by (unfold k,level in Ek;lia).
 exact (face_stepW n0 z M fr qe (S C) _ (S q) (S (mk2 C)) (secondLow k) src lo hi HI fs Ek N4 Z1 Zc Ew Sh
   (pass_empty_low n z M fr qe ltac:(fold k;lia) Rt LP) Gd Fr Cap Start Nx).
Qed.
Lemma low_grow k z :
 lin3e653_start.horizonX k<lin3e668_law.finalCall (rootDate k) ->
 lin3f27_fold.rowsGrow (rowsW k z (secondLow k))<=lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z).
Proof.
 intro Xm. unfold rowsW,lin3i48_shape.rowsOf,lin3v18_second.secondLow,lin3i48_shape.secondRow. cbv zeta.
 cbn [lin3f27_fold.rowsGrow]. apply Nat.add_le_mono_r. unfold lin3f27_link.rowGrow.
 set (x:=lin3e653_start.horizonX k) in *. set (m:=lin3e668_law.finalCall (rootDate k)) in *.
 destruct (m-x) as [|a] eqn:E;[lia|].
 replace (S m-S x) with (S a) by lia. replace (S m-x) with (S (S a)) by lia.
 cbn [lin3e716_iter.savedCount]. replace (S x+a) with (x+S a) by lia.
 pose proof (Nat.div_mod_eq x 2). pose proof (Nat.div_mod_eq (S x) 2).
 pose proof (Nat.mod_upper_bound x 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S x) 2 ltac:(lia)).
 rewrite (Nat.mul_succ_l (S a)). lia.
Qed.
Theorem front_bandW n z fr qe u0 sv h lo hi HI fs v :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> rootDate k<=u0<=S (rootDate k) ->
 lin3e653_start.horizonX k<lin3e668_law.finalCall (rootDate k) ->
 guardsFW n z fr qe u0 sv (S q) h (secondLow k) lo hi HI fs ->
 lin3v08_fold.uT n<=v+2 -> v<=lin3v08_fold.uT n+2 ->
 v*(PK k+3)+2*q+7<=qe -> qe<=v*(PK k+3)+2*q+16*(PK k+3)+40 ->
 frontFW n z qe u0 sv (S q) (secondLow k).
Proof.
 intros k q K U0 Xm (Cm & Hh & _ & G1 & _) V1 V2 QL QH. subst k q.
 pose proof (low_grow (level n) z Xm) as LG.
 pose proof (lin3v06_grow.coarse_all n z K) as (R1 & R2 & R3 & Cn & G).
 unfold frontFW. cbv zeta. intros q' W.
 unfold winFW in W. cbv zeta in W. destruct W as [Lo Hi].
 cbn [lin3i42_low.rowsLowG lin3f27_fold.rowsGrow] in Lo,Hi.
 cbv zeta in R1,R2,R3,Cn,G,G1.
 unfold lin3i48_shape.rootRow in G. cbn [lin3f27_fold.rowsGrow] in G.
 destruct G1 as (_ & _ & _ & _ & Gw & _).
 pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gw) as Sv0. clear Gw.
 assert (Sv:lin3e716_iter.savedCount (lowD (level n) 3) (lin3e504_hist.due (level n) 0) u0
   (u0/2) (S (lastTurn (level n))-u0)<=u0/2+1).
 { revert Sv0. destruct (S (lastTurn (level n))-u0) as [|a].
   - intros _. cbn [lin3e716_iter.savedCount]. lia.
   - intro Sv0. change (lin3e716_iter.savedCount (lowD (level n) 3) (lin3e504_hist.due (level n) 0) u0
       (u0/2) (S a)) with (lin3e716_iter.savedCount (lowD (level n) 3) (lin3e504_hist.due (level n) 0)
       u0 h (S a)). lia. }
 clear Sv0.
 unfold lin3f27_link.rowGrow in G,Hi.
 destruct (lin3v05_band.top_facts (level n) z K) as (HF & HT & L1 & L2 & Hz & _ & _). cbv zeta in HF,HT,L1,L2.
 assert (N:n=z+3) by (unfold level in K;lia).
 destruct (lin3v05_front.cnt_closed (S n)) as [C1 C2].
 replace (S n+2) with (S (5+z)) in C1,C2 by lia. rewrite Nat.pow_succ_r' in C1,C2.
 assert (F5:1024<=4^(5+z)).
 { pose proof (Nat.pow_le_mono_r 4 5 (5+z) ltac:(lia) ltac:(lia)) as H5. change (4^5) with 1024 in H5. exact H5. }
 assert (TL:2*turnsLeft (S n) (18+4*lastTurn (level n)+2)+8*lastTurn (level n)+43>=cntA (S n) false /\
   2*turnsLeft (S n) (18+4*lastTurn (level n)+2)+8*lastTurn (level n)+41<=cntA (S n) false).
 { unfold lin3e705_end.turnsLeft,lin3e705_end.leftCount.
   revert Cn. generalize (cntA (S n) false),(lastTurn (level n)). intros c q Cn.
   destruct (Nat.even c);
    (match goal with |- context [?w/2] => pose proof (Nat.div_mod_eq w 2) as E1;
       pose proof (Nat.mod_upper_bound w 2 ltac:(lia)) as E2;revert E1 E2;generalize (w/2),(w mod 2) end);
    intros a b E1 E2;split;lia. }
 unfold lin3v08_fold.uT in V1,V2.
 set (u:=turnsLeft (S n) (18+4*lastTurn (level n)+2)) in *. clearbody u.
 match type of Sv with ?a<=_ => set (sc1:=a) in *;clearbody sc1 end.
 match type of G with ?a+_+_+_+_+_<=_ => set (sc2:=a) in *;clearbody sc2 end.
 change (dP (lowD (level n) 3)) with (Pnx (PK (level n))) in Lo,G,Hi.
 assert (EY:Pnx (PK (level n))+3+1=4*(PK (level n)+3)) by (unfold Pnx;lia).
 assert (EX:PK (level n)+3=2*P0K (level n)+5) by (unfold PK;lia).
 assert (EP:PK (level n)=2*P0K (level n)+2) by reflexivity.
 assert (EN:Pnx (PK (level n))+3=4*PK (level n)+11) by (unfold Pnx;lia).
 pose proof (Nat.mul_le_mono_r _ _ (PK (level n)+3) F5) as FX.
 revert Lo Hi LG. generalize (lin3i42_low.rowsLowG (rowsW (level n) z (secondLow (level n)))),
  (lin3f27_fold.rowsGrow (rowsW (level n) z (secondLow (level n)))). intros low' grow' Lo Hi LG.
 revert Lo Hi LG G Sv QL QH R1 R2 R3 Cn C1 C2 TL EY EX EP EN HF HT L1 L2 Hz N K FX F5 V1 V2 Cm Hh U0.
 generalize (4^(5+z)),(P0K (level n)),(PK (level n)+3),(Pnx (PK (level n))+3),(dP (profile (level n) (S z))),
  (rootDate (level n)),(lastTurn (level n)),(cntA (S n) false),
  (lin3i42_low.rowsLowG (lin3i48_shape.rowsOf (level n) z)),
  (lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf (level n) z)).
 generalize (Pnx (PK (level n))),(PK (level n)).
 intros pn pk F p0 X Y T C q c low grow. intros.
 set (d:=S q-u0) in *.
 assert (D:d+u0=q+1) by (unfold d;lia).
 assert (A1:2*F+2<=v+4*d) by lia.
 assert (A2:3*(v+4*d)<=22*F) by lia.
 assert (B1:T+3<=F*X) by (rewrite EX;exact L2).
 assert (B2:F*X<=T+3*F).
 { rewrite EX. replace (2*p0+5) with ((2*p0+2)+3) by lia. rewrite Nat.mul_add_distr_l. lia. }
 pose proof (lin3v05_front.lin_lo v d X Y F T A1 B1 EY) as P1.
 pose proof (lin3v05_front.lin_hi v d X Y F T A2 B2 EY) as P2.
 clearbody d. revert Lo Hi LG G QL QH P1 P2 FX. generalize (v*X),(d*Y),(S (S q)-C),(F*X),(1024*X). intros vX dY e FXp X1k. intros.
 pose proof (Nat.div_mod_eq C 2) as H1. pose proof (Nat.mod_upper_bound C 2 ltac:(lia)) as H2.
 pose proof (Nat.div_mod_eq u0 2) as H3. pose proof (Nat.mod_upper_bound u0 2 ltac:(lia)) as H4.
 revert G Hi LG Sv H1 H2 H3 H4. generalize (e*Y),(C/2),(C mod 2),(u0/2),(u0 mod 2). intros eY ch cm uh um. intros. unfold Pnx in *. lia.
Qed.
Theorem low_first_step n0 z M fr qe v (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lastPass n M fr qe -> rootFL n -> lin3e653_start.horizonX k<lin3e668_law.finalCall C ->
 lin3i48_level.entryW n z -> lin3v14_face.shapeF n z ->
 guardsFW n z fr qe C (lin3e720_land.slots k C) (S q) (mk2 C) (secondLow k) lo hi HI fs ->
 lin3v08_fold.uT n<=v+2 -> v<=lin3v08_fold.uT n+2 ->
 v*(PK k+3)+2*q+7<=qe -> qe<=v*(PK k+3)+2*q+16*(PK k+3)+40 ->
 lin3v14_face.capF n (S z) M ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C Ek Z1 Zc LP Rt Xm Ew Sh Gd V1 V2 QL QH Cap Start Nx.
 exact (low_step n0 z M fr qe src lo hi HI fs Ek Z1 Zc LP Rt Ew Sh Gd
   (front_bandW n z fr qe C _ _ lo hi HI fs v Ek ltac:(fold k C;lia) Xm Gd V1 V2 QL QH) Cap Start Nx).
Qed.
Theorem low_empty_band_step n0 z M fr qe v (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lastPass n M fr qe -> rootEL n -> lin3e653_start.horizonX k<lin3e668_law.finalCall C ->
 lin3i48_level.entryW n z -> lin3v14_face.shapeF n z ->
 guardsFW n z fr qe (S C) (lin3v15_empty.emptySlot k) (S q) (S (mk2 C)) (secondLow k) lo hi HI fs ->
 lin3v08_fold.uT n<=v+2 -> v<=lin3v08_fold.uT n+2 ->
 v*(PK k+3)+2*q+7<=qe -> qe<=v*(PK k+3)+2*q+16*(PK k+3)+40 ->
 lin3v14_face.capF n (S z) M ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C Ek Z1 Zc LP Rt Xm Ew Sh Gd V1 V2 QL QH Cap Start Nx.
 exact (low_empty_step n0 z M fr qe src lo hi HI fs Ek Z1 Zc LP Rt Ew Sh Gd
   (front_bandW n z fr qe (S C) _ _ lo hi HI fs v Ek ltac:(fold k C;lia) Xm Gd V1 V2 QL QH) Cap Start Nx).
Qed.
