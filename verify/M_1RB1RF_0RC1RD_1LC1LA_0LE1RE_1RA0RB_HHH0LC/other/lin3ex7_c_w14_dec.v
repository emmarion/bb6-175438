From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e227_upper lin3e318_ratio lin3e318_three lin3e35_kap lin3e38_lvl lin3e41_tow lin3e437_six lin3e565_tail lin3e570_row lin3e584_plan lin3e584_row lin3e641_begin lin3e648_initial lin3e653_find lin3e653_site lin3e653_start lin3e659_bound lin3e663_rate lin3e668_law lin3e671_law lin3e695_law lin3e699_guard lin3e716_iter lin3e725_tag lin3e728_guard lin3e729_caller lin3e729_ready lin3e763_facts lin3e765_back lin3e787_stop lin3e83_law lin3ex7_c_w12_level lin3ex7_c_w14_facts lin3ex7_pow lin3f01_guard lin3f27_link lin3f34_entry lin3f34_rows lin3f56_shape lin3f58_third lin3f59_rows lin3f68_rooms lin3i12_four lin3i12_scale lin3i22_rear lin3i29_keep lin3r_rules lin3v05_end lin3v19_floor lin3v22_rows lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows lin3v23_rowt lin3w06_clear lin3w07_pair lin3w07_rows lin3w12_guards lin3w12_rowg lin3w14_head.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e38_lvl lin3e41_tow lin3e223_place lin3e227_upper lin3e659_bound lin3e671_law.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e716_iter lin3e318_three lin3e663_rate lin3e695_law.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e653_find lin3e695_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e437_six lin3e653_start lin3e565_tail lin3e570_row lin3e725_tag.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e671_law lin3e223_place lin3e83_law lin3e35_kap lin3e787_stop lin3e699_guard lin3f01_guard.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3f01_guard lin3e659_bound lin3e716_iter lin3e695_law lin3e653_find.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e725_tag lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX.
From L3 Require Import lin3e728_guard lin3e729_caller lin3f27_link.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3f27_link.
Import ListNotations.
From L3 Require Import lin3f34_rows lin3f34_entry lin3e584_row lin3e695_law lin3e787_stop lin3f01_guard.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3f56_shape lin3e570_row lin3f27_link lin3e659_bound lin3e729_caller lin3e716_iter lin3e318_three lin3e725_tag lin3e729_ready lin3e663_rate lin3f58_third lin3f59_rows lin3e765_back lin3f34_rows lin3f34_entry lin3e653_site lin3e653_find lin3e653_start lin3e565_tail.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt rowPrice tollL rowFund returnFields rowGrow midLow rowFront botMg limitAt fourthAge.
From L3 Require Import lin3e584_plan lin3e725_tag lin3f34_entry lin3f68_rooms lin3f27_link.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
From L3 Require Import lin3w14_head.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Notation indexAge := lin3e765_back.indexAge.
Local Notation fourthAge := lin3e653_site.fourthAge.
Local Notation limitAt := lin3e653_find.limitAt.
Local Notation frontOf := lin3w12_rowg.frontOf.
Local Notation backF1 := lin3w12_guards.backF1.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Theorem cut_ord4 k j a m u v fr :
 let d:=profile k (S j) in let r:=amount k (S j) in
 k=S j+a+6 -> limitAt d r m=u ->
 u<m -> 2*(8*k+96+16*j)<=u ->
 (tollL (PL k (5+j))<=rowPrice d r u)%Z -> wideMarker d r u+2<=u/2 -> 0<wideMarker d r (m-1) ->
 lin3v23_rows.rowDec4 (d,r,u,m,v) fr.
Proof.
 intros d r Ek L J U0 Toll Ha Hb. assert (K:7<=k) by lia.
 pose proof (lin3e763_facts.generated_facts k (S j) a ltac:(lia) Ek) as F.
 destruct (proj1 (proj1 F)) as (P & Lm & C & _). fold d in P,Lm,C.
 pose proof (lin3f59_rows.profile_basic k (S j) m K ltac:(lia)) as (_ & _ & Pl & _).
 change (plainRow d r) in Pl.
 pose proof (lin3e729_ready.ready_higher k (S j) r a _ m K Ek F ltac:(intro H;discriminate H)) as Rd.
 cbv zeta in Rd. fold d in Rd. rewrite L in Rd.
 pose proof (proj1 (proj2 (proj2 (Rd J)))) as Rp.
 pose proof (lin3w06_clear.row_clear d r k j u K ltac:(lia) P Lm C Pl U0) as Cl.
 assert (R2:2<=lin3e663_rate.retreat (3+S j)).
 { change (3+S j) with (S (3+j)). unfold lin3e663_rate.retreat. pose proof (Nat.pow_nonzero 4 (3+j) ltac:(lia)). lia. }
 split;[lia|]. right. split;[exact J|]. split;[exact Rp|]. split;[exact Cl|].
 exact (lin3i29_keep.keep_from d r (3+S j) u m Rp Rd J R2 ltac:(rewrite P;exact Toll) Ha Hb).
Qed.
Theorem cut_fourth4 k a m u v fr :
 let d:=profile k 0 in let r:=amount k 0 in
 k=a+7 -> limitAt d r m=u ->
 u<m -> 2*(8*k+80)<=u ->
 (tollL (PL k 4)<=rowPrice d r u)%Z -> wideMarker d r u+2<=u/2 -> 0<wideMarker d r (m-1) ->
 lin3v23_rows.rowDec4 (d,r,u,m,v) fr.
Proof.
 intros d r Ek L J U0 Toll Ha Hb. assert (K:7<=k) by lia.
 destruct (lin3e641_begin.fourth_credit k a Ek) as (P & Lm & C & _). fold d in P,Lm,C.
 pose proof (lin3f59_rows.profile_basic k 0 m K ltac:(lia)) as (_ & _ & Pl & _).
 change (plainRow d r) in Pl.
 pose proof (lin3e729_ready.ready_higher k 0 r (S a) _ m K ltac:(lia) (lin3e648_initial.fourth_facts k a Ek) (fun _=>eq_refl)) as Rd.
 cbv zeta in Rd. fold d in Rd. rewrite L in Rd.
 pose proof (lin3i12_four.fourth_rapid k a Ek) as Rp. change (rapid d) in Rp.
 pose proof (proj1 (lin3i12_scale.fourth_lean_any d r k u K P Lm C Pl Rp U0)) as Cl.
 split;[lia|]. right. split;[exact J|]. split;[exact Rp|]. split;[exact Cl|].
 exact (lin3i29_keep.keep_from d r 3 u m Rp Rd J ltac:(cbn;lia) ltac:(rewrite P;exact Toll) Ha Hb).
Qed.
Lemma slots_shape d r u : 9<=u -> let '(_,_,a,b):=returnFields d r u in
 (match a with Some _=>true | None=>false end,match b with Some _=>true | None=>false end)=
 match (u-9) mod 4 with 0=>(false,false) | 1=>(true,false) | 2=>(false,true) | _=>(true,true) end.
Proof.
 intro U. pose proof (lin3v22_rows.kind_shape d r u U) as S. pose proof (lin3v22_rows.mod_shift u U) as M.
 pose proof (Nat.mod_upper_bound u 4 ltac:(lia)) as B. rewrite M. unfold lin3f68_rooms.fshape in S.
 destruct (returnFields d r u) as [[[x y] a] b].
 destruct (u mod 4) as [|[|[|[|c]]]];[..|lia];destruct a,b;cbn in S |- *;try discriminate S;reflexivity.
Qed.
Lemma half_pos u : 9<=u -> exists a,u/2=S a.
Proof. intro U. exists (u/2-1). pose proof (Nat.div_mod_eq u 2) as E. pose proof (Nat.mod_upper_bound u 2 ltac:(lia)). lia. Qed.
Lemma front_cut4 d r u m fr : 9<=u -> u<m ->
 lin3v23_rowt.rowFront4 d r u m (returnFields d r u) fr=frontOf ((u-9) mod 4).
Proof.
 intros U J. pose proof (slots_shape d r u U) as S. unfold lin3v23_rowt.rowFront4.
 replace (m-u) with (Datatypes.S (m-u-1)) by lia. cbn [lin3f27_link.midFront].
 pose proof (Nat.mod_upper_bound (u-9) 4 ltac:(lia)) as B.
 destruct (returnFields d r u) as [[[x y] a] b].
 destruct ((u-9) mod 4) as [|[|[|[|c]]]];[..|lia];destruct a,b;cbn in S;try discriminate S;reflexivity.
Qed.
Lemma front_tie4 d r u fr : 9<=u ->
 lin3v23_rowt.rowFront4 d r u u (returnFields d r u) fr=
 (if lin3ex7_c_w12_level.isF1 fr then backF1 ((u-9) mod 4) else frontOf ((u-9) mod 4)).
Proof.
 intro U. pose proof (slots_shape d r u U) as S. unfold lin3v23_rowt.rowFront4. rewrite Nat.sub_diag. cbn [lin3f27_link.midFront savedCount].
 destruct (half_pos u U) as (h & ->).
 pose proof (Nat.mod_upper_bound (u-9) 4 ltac:(lia)) as B.
 destruct (returnFields d r u) as [[[x y] a] b].
 destruct ((u-9) mod 4) as [|[|[|[|c]]]];[..|lia];destruct a,b;cbn in S;try discriminate S;destruct fr;reflexivity.
Qed.
Lemma tie_dec4 d r u v fr : 9<=u -> lin3v23_rows.rowDec4 (d,r,u,u,v) fr.
Proof.
 intro U. split;[exact U|]. left. split;[reflexivity|]. destruct (half_pos u U) as (h & ->).
 pose proof (Nat.mod_upper_bound u 4 ltac:(lia)) as B. unfold frontFits.
 destruct (u mod 4) as [|[|[|[|c]]]];[..|lia];destruct fr;cbn;first [left;exact I|left;discriminate|left;reflexivity|right;left;split;reflexivity|right;right;split;[reflexivity|discriminate]].
Qed.
Section Dec.
Variables (n z:nat) (X F U2 U3 U4:Z) (us:list Z).
Hypothesis Kz : level n=z+7.
Hypothesis K : 7<=level n.
Hypothesis EX : pK (level n)=X.
Hypothesis EF : Z.of_nat (finalK (level n))=F.
Hypothesis T : lin3ex7_c_w12_level.levelT (level n) z X F U2 U3 U4 us=true.
Hypothesis Ct : lin3ex7_c_w14_facts.childT (level n) U4 us z=true.
Local Notation k := (level n).
Local Notation fronts := (lin3ex7_c_w12_level.fronts U4 us).
Lemma rows_up a : forall i,i+a<=z ->
 lin3v23_rows.rowsDec4 (fronts i) (List.map (ordRow k) (List.seq i a)) /\
 lin3v23_rowt.rowsFront4 (fronts i) (List.map (ordRow k) (List.seq i a))=fronts (i+a).
Proof.
 induction a as [|a IH];intros i Hi.
 - cbn [List.seq List.map lin3v23_rows.rowsDec4 lin3v23_rowt.rowsFront4]. rewrite Nat.add_0_r. exact (conj Logic.I eq_refl).
 - destruct (IH (S i) ltac:(lia)) as (Dc & Fr).
   destruct (lin3ex7_c_w14_facts.above_facts k z X F U2 U3 U4 us K Kz EX EF T i Ct ltac:(lia)) as (N & _ & Case). cbv zeta in N,Case.
   cbn [List.seq List.map]. unfold ordRow at 1 3. unfold rowOf. cbv zeta.
   cbn [lin3v23_rows.rowsDec4 lin3v23_rowt.rowsFront4].
   set (d:=profile k (S i)) in *. set (r:=amount k (S i)) in *. set (m:=indexAge k i) in *.
   assert (R:lin3v23_rows.rowDec4 (d,r,limitAt d r m,m,returnFields d r (limitAt d r m)) (fronts i) /\
     lin3v23_rowt.rowFront4 d r (limitAt d r m) m (returnFields d r (limitAt d r m)) (fronts i)=fronts (S i)).
   { destruct Case as [(J & Ef & Bg & Pd & Ma & Mb)|(E & Ef)].
     - split;[|rewrite Ef;exact (front_cut4 d r _ m _ N J)].
       exact (cut_ord4 k i (k-S i-6) m _ _ _ ltac:(lia) eq_refl J Bg Pd Ma Mb).
     - rewrite E in *. split;[exact (tie_dec4 d r m _ _ N)|rewrite Ef;exact (front_tie4 d r m _ N)]. }
   destruct R as (R1 & R2). rewrite R2. split;[exact (conj R1 Dc)|].
   replace (i+S a) with (S i+a) by lia. exact Fr.
Qed.
Theorem child_dec fr3 : fronts z=F1 -> lin3v23_rows.childDec4 n z fr3.
Proof.
 intro Last. destruct (lin3ex7_c_w12_level.shape_of n z X F U2 U3 U4 us K Kz EX EF T) as (Ex & _ & _ & Ab).
 destruct (lin3ex7_c_w14_facts.third_facts k z X F U2 U3 U4 us K Kz EX EF T) as (_ & J3 & N3 & B3 & P3 & A3 & M3).
 destruct (lin3ex7_c_w14_facts.fourth_facts k z X F U2 U3 U4 us K Kz EX EF T) as (V4 & J4 & N4 & B4 & P4' & A4 & M4).
 assert (E0:k-7-z=0) by lia.
 destruct (rows_up z 0 (le_n _)) as (Dc & Fr). cbn [Nat.add] in Fr.
 assert (F0:fronts 0=frontOf ((fourthAge k-9) mod 4)).
 { cbn [lin3ex7_c_w12_level.fronts]. f_equal. unfold lin3ex7_c_w12_level.slotOf. rewrite <-V4. replace (Z.of_nat (fourthAge k)-9)%Z with (Z.of_nat (fourthAge k-9)) by lia.
   change 4%Z with (Z.of_nat 4). rewrite <-Nat2Z.inj_mod. apply Nat2Z.id. }
 assert (Lf:limitAt (profile k 0) (amount k 0) (thirdLength (horizonY k))=fourthAge k) by reflexivity.
 assert (D4:forall fr,lin3v23_rows.rowDec4 (profile k 0,amount k 0,fourthAge k,thirdLength (horizonY k),
   returnFields (profile k 0) (amount k 0) (fourthAge k)) fr).
 { intro fr. exact (cut_fourth4 k z _ _ _ fr Kz Lf J4 ltac:(clear -B4;lia) P4' A4 M4). }
 assert (Fo:forall fr,lin3v23_rowt.rowFront4 (profile k 0) (amount k 0) (fourthAge k) (thirdLength (horizonY k))
   (returnFields (profile k 0) (amount k 0) (fourthAge k)) fr=fronts 0).
 { intro fr. rewrite F0. exact (front_cut4 _ _ _ _ _ N4 J4). }
 unfold lin3v23_rows.childDec4. cbv zeta.
 split;[exact Ex|]. split.
 { unfold lin3f34_entry.rearNormal.
   split.
   { intros _. rewrite (lin3f58_third.third_row_eq k K). unfold rowOf,rowNormal,normalOK. right. exact P3. }
   split;[intro H;rewrite Ex in H;discriminate H|].
   split;[intro H;rewrite Ex in H;discriminate H|].
   split.
   { intros _. unfold lin3f34_rows.fourthRow,rowOf,rowNormal,normalOK. right. exact P4'. }
   rewrite E0. unfold shiftRows. rewrite List.app_nil_r. unfold behindRows.
   apply List.Forall_forall. intros w Iw. apply List.in_map_iff in Iw. destruct Iw as (i & <- & Is). apply List.in_seq in Is.
   destruct (lin3ex7_c_w14_facts.above_facts k z X F U2 U3 U4 us K Kz EX EF T i Ct ltac:(lia)) as (_ & _ & Case). cbv zeta in Case.
   unfold ordRow,rowOf,rowNormal,normalOK. cbv zeta.
   destruct Case as [(_ & _ & _ & Pd & _)|(E & _)];[right;exact Pd|left;rewrite E;apply le_n]. }
 split;[exact N3|]. split.
 { unfold lin3w07_rows.thirdDec3. cbv zeta. right. split;[exact J3|]. split;[clear -B3;lia|]. split;[exact P3|exact (conj A3 M3)]. }
 split.
 { unfold lin3f34_rows.fourthRow,rowOf. cbn [lin3v23_rows.rowsDec4]. split;[apply D4|]. rewrite Fo. exact Dc. }
 unfold lin3f34_entry.rearRows. cbv zeta. rewrite Ex,E0. unfold shiftRows. rewrite List.app_nil_r.
 unfold lin3f34_rows.thirdRow,lin3f34_rows.fourthRow,rowOf. cbv zeta. cbn [lin3v23_rowt.rowsFront4]. rewrite Fo.
 unfold behindRows. rewrite Fr,Last. reflexivity.
Qed.
Theorem ends_of : (U2+4<=F)%Z -> lin3w07_pair.secondEnds0 n.
Proof.
 intro G. destruct (lin3ex7_c_w14_facts.second_facts k z X F U2 U3 U4 us K Kz EX EF T) as (N & Le & Hi & Lo & _).
 pose proof (proj1 (lin3ex7_c_w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF T)) as V2.
 unfold lin3w07_pair.secondEnds0. cbv zeta. split;[clear -EF V2 G;lia|].
 unfold lin3e728_guard.endsFit. cbv zeta.
 split;[destruct (half_pos (horizonX k) N) as (h & E);pose proof (Nat.div_le_lower_bound (horizonX k) 2 2 ltac:(lia) ltac:(lia));lia|].
 split;[|exact Lo].
 pose proof (regPL k 2 ltac:(lia)) as Sz. pose proof (lin3e318_ratio.toll_ratio _ Sz) as TR. cbv zeta in TR. destruct TR as (_ & _ & Rr & _).
 change (dP (secondD k)) with (PL k 2) in *. lia.
Qed.
End Dec.
Theorem child_level_step_two n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=1000000)%Z ->
 chooseStop k q=CrossTwo -> tailArith k q CrossTwo ->
 rootFirst k C -> 12<=C -> C+3<=q -> C mod 4=1 ->
 pK k=X -> Z.of_nat (finalK k)=F ->
 lin3ex7_c_w12_level.levelT k z X F U2 U3 U4 us=true -> lin3ex7_c_w14_facts.childT k U4 us z=true -> (U2+4<=F)%Z ->
 lin3ex7_c_w12_level.fronts U4 us z=F1 ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (19+4*q) (3*P+9) (2*PK k+4) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (19+4*q) (3*P+9) (2*PK k+4).
Proof.
 intros n k q P C Ek K4 Z1 Zc Cs Ta First C12 Cq3 M1 EX EF T Ct G Last Start Nx.
 assert (K7:7<=k) by lia.
 destruct (lin3ex7_c_w12_level.row2 k z X F U2 U3 U4 us K7 Ek EX EF T) as (_ & St & S2 & _).
 destruct (lin3ex7_c_w14_facts.second_facts k z X F U2 U3 U4 us K7 Ek EX EF T) as (_ & _ & _ & _ & Wp).
 exact (child_step_two_T n0 z src Ek K4 Z1 Zc (lin3ex7_c_w12_level.level_entry k z X F U2 U3 U4 us K7 Ek EX EF T) S2 (or_introl First) Cs Ta
   First C12 Cq3 M1 Wp St (ends_of n z X F U2 U3 U4 us Ek K7 EX EF T G) (child_dec n z X F U2 U3 U4 us Ek K7 EX EF T Ct _ Last) Start Nx).
Qed.
End WidthS.
