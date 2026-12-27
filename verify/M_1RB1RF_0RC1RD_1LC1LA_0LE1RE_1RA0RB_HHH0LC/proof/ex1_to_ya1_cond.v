(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e105_to_e707_train e110_to_h08_path e111_to_e612_bound e17_to_f74_low e184_to_e227_upper e202_to_i05_turn
 e20_to_ex5_tie e232_to_e493_land e239_to_e506_start e259_to_i38_budget e289_to_f80_f31_ten e30_to_e40_chk e331_pack_to_pack e343_to_e695_law
 e39_to_w08_pow e437_to_e566_core e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e477_to_f03_head e491_to_e706_join e499_to_e512_hit
 e547_to_h17_limit e648_to_x93_return e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e687_to_x04_spent e708_to_x04_series e714_to_x04_gap
 e715_to_v19_ctwo e724_to_f80_f23_bottom e725_space_to_space e736_to_x05_slot e742_to_v05_band e74_to_e196_spill e756_to_i22_rear e786_to_v10_fold
 e84_to_e714_step ex6u_to_i31_tower f14_to_v07_marg f17_to_h93_rows f29_to_v23_size f55_to_w32_cstop i04_to_v06_grow i12_to_w12_guards
 i24_to_v22_second i47_to_v14_pinchs v14_to_v15_turn v19_to_w37_seed.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3v22_root.
Import Individual62 lin3b2_rle lin3e20_zone lin3e223_place lin3e257_measured lin3e714_train lin3e720_land lin3e722_price lin3e724_origin lin3e551_gap
 lin3e668_law lin3e257_gate lin3e42_fast lin3e548_cut lin3e671_law lin3e504_hist lin3e38_lvl lin3e259_index.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e27_geo.lam2.
Lemma root_guard_zero2 k C :
 7<=k -> firstOver k C -> 12<=C -> C mod 4=0 ->
 lin3f54_fee.botGuard2 (upperP k) lin3f27_link.FE (slots k C) /\
 lin3f27_link.botMg (slots k C)=1%Z /\ lin3f27_link.botFront lin3f27_link.FE (slots k C)=lin3f27_link.FE.
Proof.
 intros K F L M. rewrite (lin3i20_kinds.slots_zero k C L M). cbv zeta.
 set (u:=S (finalCall C)).
 assert (V:4*u+7<C).
 { unfold u,finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
   pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia. }
 split;[|split;reflexivity].
 exact (lin3i20_kinds.rich_tagged _ _ (lin3e724_origin.return_price k C u (PeanoNat.Nat.lt_le_incl _ _ K) F V)).
Qed.
Lemma root_guard_one2 k C :
 7<=k -> firstOver k C -> 12<=C -> C mod 4=1 ->
 lin3f54_fee.botGuard2 (upperP k) lin3f27_link.FE (slots k C) /\
 lin3f27_link.botMg (slots k C)=1%Z /\ lin3f27_link.botFront lin3f27_link.FE (slots k C)=lin3f27_link.FV.
Proof.
 intros K F L M. rewrite (lin3v10_slot.slots_one k C L M). cbv zeta.
 set (u:=S (finalCall C)). set (v:=launch u).
 assert (V:v+1=C /\ 4*u+7<C).
 { unfold v,u,launch,finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
   pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia. }
 pose proof (regA_PL k 1 ltac:(lia)) as R.
 assert (E:earlyPrice (upperP k) (outR (lowD k 3) (lin3e504_hist.due k v) (markerAt 2 v))).
 { exact (earlier k C v (PeanoNat.Nat.lt_le_incl _ _ K) F ltac:(unfold v,launch;lia) ltac:(lia)). }
 pose proof (return_price k C u (PeanoNat.Nat.lt_le_incl _ _ K) F (proj2 V)) as Rt.
 pose proof (lin3i20_kinds.rich_tagged _ _ Rt) as T.
 destruct E as (X0 & X1 & _).
 destruct (lin3f54_fee.hold_fee (upperP k) _ _ (proj1 R) T X0 X1) as [Fee _].
 split;[|split;reflexivity].
 split;[discriminate|]. split;[reflexivity|exact Fee].
Qed.
Theorem root_bottom_front k U mg fr' y e :
 let C:=rootDate k in let P:=upperP k in
 7<=k -> 12<=C -> (C mod 4=0 /\ fr'=lin3f27_link.FE \/ C mod 4=1 /\ fr'=lin3f27_link.FV) ->
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+2) ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+3*P+12<=limit P ->
 lin3f27_link.frontAt mg P lin3f27_link.FE y e ->
 exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\
  lin3f27_link.frontAt (mg+1) (Pnx P) fr' y' e' /\ y<=y'<=y+3*P+9 /\
  den (lin3e786_fields.rootBottom k U) 0inf=obj (den (lin3e786_switch.secondOut k C U) 0inf).
Proof.
 intros C P K L12 Ph R0 R2 Q Lim A.
 pose proof (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. fold C in F.
 pose proof (proj1 (regPL k 1 ltac:(lia))) as L976. change (976<=P) in L976.
 assert (G:lin3f54_fee.botGuard2 P lin3f27_link.FE (slots k C) /\
   lin3f27_link.botMg (slots k C)=1%Z /\ lin3f27_link.botFront lin3f27_link.FE (slots k C)=fr').
 { destruct Ph as [[M ->]|[M ->]];[exact (root_guard_zero2 k C K F L12 M)|exact (root_guard_one2 k C K F L12 M)]. }
 destruct G as (Bg & Mg & Fr).
 destruct (lin3f80_f54_fee.bottom_link2 mg P lin3f27_link.FE (slots k C) y e R0 R2 ltac:(lia) Bg
   (lin3f31_ten.botRoom_weak P _ (y-Z.to_nat (mg-536870912)) ltac:(lia)) Lim A) as (obj & len & e' & y' & Run & End & W & Dn).
 rewrite Mg,Fr in End.
 exists obj,len,e',y'. split;[exact Run|]. split;[exact End|]. split;[clear -W;lia|].
 rewrite (lin3i08_join.bottom_slots k U). exact (Dn _).
Qed.
End lin3v22_root.

Module lin3v23_head.
Import lin3e41_tow lin3e221_loop lin3b2_rle lin3e525_tick lin3e671_law lin3e223_place lin3e35_kap lin3e699_guard lin3e331_unit lin3f10_guard
 lin3e787_seed lin3e714_train lin3e38_lvl lin3e437_six lin3e554_source lin3e720_second lin3e668_law lin3f16_older lin3f17_row lin3e728_guard
 lin3e729_slots lin3e20_zone lin3e786_switch lin3e695_law lin3e705_end lin3e659_bound lin3e729_caller lin3e716_iter lin3e664_prefix lin3f27_fold
 lin3e653_start lin3f71_body lin3e725_tag lin3f27_link lin3i24_top lin3v19_hbot.
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow
 wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg
 lin3e653_find.limitAt lin3e653_site.fourthAge.
Theorem second_gaps_front r k C fr q s :
 let P2:=Pnx (upperP k) in let d:=secondD k in let r2:=initialUpper k in
 let m:=finalCall C in let x:=horizonX k in let w:=wideMarker d r2 m in
 (1<=r)%Z -> 7<=k -> 64<=q -> q+m<=limit P2 ->
 frontAt r P2 fr q s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  frontAt r P2 (afterGaps fr w) (q+w-gapAdj fr w) e /\ w<=m/2 /\
  forall B,den (secondTail k C B) 0inf=obj (den (rearAfter d r2 x (x/2) (S (m-x)) B) 0inf).
Proof.
 intros P2 d r2 m x w R K Q Lim A.
 pose proof (plain_second k (PeanoNat.Nat.lt_le_incl _ _ K)) as Pl. fold d r2 in Pl.
 destruct (emitted_tags d r2 m Pl) as (Len & Tg). fold w in Len,Tg.
 destruct (usable d r2 m (proj1 Pl)) as (Wm & _). fold w in Wm.
 pose proof (Nat.Div0.mul_div_le m 2) as Hm.
 change (dP d) with P2 in Tg.
 assert (L:128<=P2) by (pose proof (proj1 (regPL k 1 ltac:(lia))) as F1';change (976<=upperP k) in F1';unfold P2,Pnx;lia).
 destruct (gaps_front r P2 fr _ q s R L Tg Q ltac:(rewrite Len;lia) A) as (e & E & Me).
 rewrite Len in Me.
 do 2 eexists. exists e. split;[exact (lin3f79_base.vtrainC_okL _ _ _ E)|]. split;[exact Me|]. split;[exact Wm|].
 intro B. unfold secondTail. cbv zeta. fold d r2 m x w. rewrite trailRuns_den,markers. reflexivity.
Qed.
Definition childSecondF n (f:bool) mg3 fr3 : Prop :=
 let k:=level n in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 let T:=S (m-x) in let v:=returnFields d r2 x in
 let lo:=4*P+45 in let hi:=limit P+P+2+m/2 in
 rOK mg3 /\
 forall q s,lo<=q<=hi -> lin3f17_row.rowAt 21 P2 f q 3 s ->
  exists obj len e q',lin3f79_base.StepOKL s obj len e /\
   frontAt mg3 (Pnx P2) fr3 q' e /\
   q+T*(P2+3)<=q'<=q+T*(P2+3)+x/2+3*P2+10 /\
   forall Tt,den (rearAfter d r2 x (x/2) T (slotRuns P2 v Tt)) 0inf=obj (den Tt 0inf).
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Theorem child_second_anyF n z f :
 let k:=level n in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let x:=horizonX k in
 let v:=returnFields d r2 x in
 k=z+7 -> lin3w07_pair.secondEnds0 n -> childSecondF n f (21+botMg v)%Z (botFront lin3f27_link.FE v).
Proof.
 intros k C P d r2 x v Kz (T5 & EF).
 set (m:=finalCall C). set (T:=S (m-x)).
 assert (K:7<=k) by lia.
 destruct (lin3e668_law.final_bounds k C (PeanoNat.Nat.lt_le_incl _ _ K) (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K))) as [XF _]. cbv zeta in XF. fold x C m in XF.
 destruct (lin3v06_coarse.dates_digits n z Kz) as (_ & CH & _). cbv zeta in CH. fold k C in CH.
 destruct (lin3v05_band.top_facts k z Kz) as (HF & _). cbv zeta in HF.
 assert (C12:4*m<=C).
 { unfold m,lin3e668_law.finalCall. pose proof (Nat.div_mod_eq (C-12) 4) as Dv.
   revert Dv. generalize ((C-12)/4),((C-12) mod 4). intros. lia. }
 assert (EP:P=8*P0K k+16) by (unfold P,lin3e223_place.upperP,Pnx,PK;lia).
 assert (MP:m<=P) by (clear -C12 CH HF EP;lia).
 assert (H2:forall a,a/2<=a) by (intro a;apply Nat.Div0.div_le_upper_bound;lia).
 pose proof (H2 x) as X2'. pose proof (H2 m) as M2'.
 fold k C m x in T5.
 destruct (lin3f71_body.body_rooms P T (x/2) (m/2) T5 ltac:(unfold T;clear -XF MP C12 CH HF EP;lia) ltac:(clear -XF MP X2';lia) ltac:(clear -MP M2';lia)) as (A & B & E).
 pose proof (lin3e728_guard.two_ends k C K (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) EF) as Gd.
 destruct (Nat.eq_dec (x mod 4) 0) as [D|D].
 - destruct (lin3w07_pair.second_pair_guard k C _ _ K Gd D A B E) as (nn & y & g & Ev & Bg).
   fold d r2 x in Ev. unfold v. rewrite Ev.
   unfold childSecondF. cbv zeta. fold k C P d r2 x m. rewrite Ev.
   change (21+botMg (nn,sixGap (Pnx P),Some y,Some g))%Z with (21+2)%Z.
   change (botFront lin3f27_link.FE (nn,sixGap (Pnx P),Some y,Some g)) with lin3f27_link.F1.
   split;[unfold rOK;lia|].
   intros q s Q M.
   destruct (lin3w07_pair.body_link_pair 21 d r2 x (m-x) nn y g f _ _ q s Bg Q M) as (o1 & l1 & e1 & y1 & Run1 & M1 & W1 & D1).
   exists o1,l1,e1,y1. split;[exact Run1|]. split;[exact M1|]. split;[exact W1|exact D1].
 - pose proof (lin3v22_second.second_body_guard_any k C _ _ K Gd D A B E) as Bg.
   unfold childSecondF. cbv zeta. fold k C P d r2 x m v.
   split;[pose proof (botMg_bound v);unfold rOK;lia|].
   intros q s Q M.
   destruct (body_link2 21 d r2 x (m-x) v f _ _ q s Bg Q M) as (o1 & l1 & e1 & y1 & Run1 & M1 & W1 & D1).
   exists o1,l1,e1,y1. split;[exact Run1|]. split;[exact M1|]. split;[exact W1|exact D1].
Qed.
Local Transparent secondOut.
End lin3v23_head.

Module lin3v23_low.
Import lin3e41_tow lin3e221_loop lin3r_rules lin3e671_law lin3e223_place lin3e35_kap lin3e699_guard lin3f01_site lin3e707_token lin3e696_law
 lin3e437_six lin3e554_source lin3e668_law lin3e756_wide lin3e584_row lin3e786_switch lin3e786_test lin3e695_law lin3e787_stop lin3f01_guard
 lin3f03_guard lin3e705_end lin3f18_sweep lin3e659_bound lin3e729_caller lin3f27_fold lin3e653_start lin3f02_site lin3f27_link lin3v19_hbot.
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lastTurn lin3e671_law.rootDate P0K
 lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow
 rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Lemma low_floorR lowa lowb n z hh cb :
 let k:=level n in let q:=lastTurn k in let D:=dP (lin3e584_row.profile k (S z)) in
 k=z+7 -> 2*hh<=8*q+42 -> 2*D+64<=lin3v23_chain.low10R lowa lowb n hh cb.
Proof.
 intros k q D K Hh.
 pose proof (lin3v19_floor.base_floor n z hh K Hh) as BF. cbv zeta in BF. fold k D in BF.
 destruct (lin3v05_band.top_facts k z K) as (_ & _ & _ & _ & _ & FL & _). cbv zeta in FL.
 unfold lin3v23_chain.low10R.
 match goal with |- _<=Nat.max ?a ?b =>
   pose proof (Nat.le_max_r a b) as MX;
   assert (BX:lin3v19_hbot.baseH n hh<=b) by (rewrite <-!Nat.add_assoc;apply Nat.le_add_r);
   revert MX BX;generalize (Nat.max a b),b end.
 intros mx bb MX BX. lia.
Qed.
Definition handOKR lowa lowb n z hh rc cb : Prop :=
 lin3i25_band.irrBand (S n) (lin3v19_floor.resOf n) /\
 lin3v17_lopen.handFacts (S n) (lin3v23_chain.childSizeR lowa lowb n z hh rc cb) /\
 (forall kd hd y len,lin3v23_chain.childSizeR lowa lowb n z hh rc cb kd hd y len -> exists v,y=S v /\ lin3v17_lsize.handWin (S n) v).
End lin3v23_low.

Module lin3x32_frame.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate
 lin3e669_align.rootLen lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP
 lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns
 lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Definition lineEntry (n z:nat) (dst:Q*tape) : Prop :=
 exists lowa lowb hh rc cb,lin3v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst /\ lin3v23_low.handOKR lowa lowb n z hh rc cb.
End lin3x32_frame.

Module lin3ex1_levels.
(* What a level step is (stepAt) and the induction over the levels (never_halts): from an entered level k0 >= 8 on, a step at every level gives that the machine never halts. *)
Import lin3r_rules lin3e221_loop.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation lineEntry := lin3x32_frame.lineEntry.
Local Notation stepTo src P := (exists dst,src -[tm]->+ dst /\ P dst).
Definition entry (k:nat) (c:Q*tape) : Prop := nextAt (k-5) (k-7) false (Wk (k-4) (k-7)) c.
Definition regular (k:nat) (c:Q*tape) : Prop := c0 -[tm]->+ c /\ entry k c.
Lemma shift8 k : 8<=k -> exists j,k=8+j. Proof. intro H. exists (k-8). lia. Qed.
Definition stepAt (k:nat) : Prop := match k mod 4 with
 | 0 => forall c,regular k c -> stepTo c (lineEntry (k-4) (k-7))
 | 1 => forall c d,c0 -[tm]->+ c -> c -[tm]->+ d -> lineEntry (k-5) (k-8) d -> stepTo c (regular (S k))
 | _ => forall c,regular k c -> stepTo c (regular (S k)) end.
Lemma mod_next k : S k mod 4=match k mod 4 with 3 => 0 | m => S m end.
Proof.
 pose proof (Nat.div_mod_eq k 4) as E. pose proof (Nat.mod_upper_bound k 4 ltac:(discriminate)) as B.
 destruct (k mod 4) as [|[|[|[|m]]]];[| | | |clear - B;lia];symmetry;[apply (Nat.mod_unique _ _ (k/4))|apply (Nat.mod_unique _ _ (k/4))|apply (Nat.mod_unique _ _ (k/4))|apply (Nat.mod_unique _ _ (S (k/4)))];clear - E;lia.
Qed.
Lemma past k c : 8<=k -> k mod 4<>1 -> stepAt k -> stepAt (S k) -> regular k c -> exists k' c',(k'=S k \/ k'=S (S k)) /\ k' mod 4<>1 /\ c -[tm]->+ c' /\ regular k' c'.
Proof.
 intros K8 N S1 S2 R. pose proof (mod_next k) as M1. pose proof (mod_next (S k)) as M2. unfold stepAt in S1,S2.
 destruct (k mod 4) as [|[|m]] eqn:M;[|contradiction|].
 - rewrite M1 in S2,M2. destruct (S1 c R) as (d & Run & En). destruct (shift8 k K8) as (j & E). subst k.
   destruct (S2 c d (proj1 R) Run En) as (e & Run2 & R2). exists (S (S (8+j))),e. split;[right;reflexivity|]. split;[rewrite M2;discriminate|]. exact (conj Run2 R2).
 - destruct (S1 c R) as (d & Run & R1). exists (S k),d. split;[left;reflexivity|]. split;[rewrite M1;destruct m as [|[|m]];discriminate|]. exact (conj Run R1).
Qed.
Theorem never_halts k0 c : 8<=k0 -> k0 mod 4<>1 -> regular k0 c -> (forall k,k0<=k -> stepAt k) -> ~halts tm c0.
Proof.
 intros K9 M0 R St.
 assert (N:~halts tm c).
 { apply (progress_nonhalt tm (fun a=>exists k,k0<=k /\ k mod 4<>1 /\ regular k a) c);[|exists k0;exact (conj (le_n _) (conj M0 R))].
   intros a (k & L & M & Ra). destruct (past k a (Nat.le_trans _ _ _ K9 L) M (St k L) (St (S k) (Nat.le_trans _ _ _ L (Nat.le_succ_diag_r k))) Ra) as (k' & b & D & M' & Run & Rb).
   exists b. split;[|exact Run]. exists k'. split;[clear - D L;lia|exact (conj M' Rb)]. }
 intro Hl. apply N. destruct R as (Start & _). exact (proj1 (halts_evstep_iff _ _ _ (progress_evstep _ _ _ Start)) Hl).
Qed.
End lin3ex1_levels.

Module lin3ya0_free.
(* The entry of a level as the level theorems use it: entryF n0 z src says that src is the start of level n0+5 = z+7 with a sound left word. seam_old is
   the identity on the entry of a line level. *)
Import lin3r_rules lin3e221_loop.
Definition entryF (n0 z:nat) (src:Q*tape) : Prop := lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src.
Theorem seam_old n z dst : lin3x32_frame.lineEntry n z dst -> lin3x32_frame.lineEntry n z dst.
Proof. exact (fun H=>H). Qed.
End lin3ya0_free.

Module lin3ya1_cond.
(* The step of a level, by route: regStep (pinch and fold), kidStep (child) and lineStep (line) are what the level theorems prove, from one level's entry
   to the next. reg_stepAt, kid_stepAt, line_stepAt turn them into stepAt k. *)
(* The level step at each route: what any theorem about a level has to give. *)
Import lin3r_rules lin3e221_loop lin3ex1_levels lin3ya0_free.
Definition regStep (n0 z:nat) : Prop := forall src:Q*tape,c0 -[tm]->+ src -> entryF n0 z src -> exists dst,src -[tm]->+ dst /\ entryF (S n0) (S z) dst.
Definition kidStep (n0 z:nat) : Prop := forall src:Q*tape,c0 -[tm]->+ src -> entryF n0 z src -> exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Definition lineStep (N:nat) : Prop := forall src dst0:Q*tape,c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (N-1) (N-4) dst0 -> exists dst,src -[tm]->+ dst /\ entryF N (N-2) dst.
Theorem reg_stepAt k : 9<=k -> k mod 4=2 \/ k mod 4=3 -> regStep (k-5) (k-7) -> stepAt k.
Proof.
 intros K M H. destruct (shift8 k (Nat.lt_le_incl _ _ K)) as (j & E). subst k. unfold stepAt. destruct M as [M|M];rewrite M;intros c (Start & En);
 destruct (H c Start En) as (dst & R & N);exists dst;(split;[exact R|]);(split;[exact (progress_trans _ _ _ _ Start R)|exact N]).
Qed.
Theorem kid_stepAt k : 8<=k -> k mod 4=0 -> kidStep (k-5) (k-7) -> stepAt k.
Proof. intros K M H. destruct (shift8 k K) as (j & E). subst k. unfold stepAt. rewrite M. intros c (Start & En). exact (H c Start En). Qed.
Theorem line_stepAt k : 9<=k -> k mod 4=1 -> lineStep (k-4) -> stepAt k.
Proof.
 intros K M H. destruct (shift8 k (Nat.lt_le_incl _ _ K)) as (j & E). subst k. unfold stepAt. rewrite M. intros c d Start Run En.
 destruct (H c d Start Run En) as (dst & R & N). exists dst. split;[exact R|]. split;[exact (progress_trans _ _ _ _ Start R)|exact N].
Qed.
End lin3ya1_cond.
