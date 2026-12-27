(* 9 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require String Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 c3_to_d28_climb c6_to_m1_ucert e105_to_e107_skel e105_to_e608_balance e105_to_e707_train e110_to_h08_path
 e111_to_e612_bound e126_to_e402_gate e131_to_f44_vnil e138_to_e758_atom e17_to_f74_low e184_to_e227_upper e197_bounds_to_dash e202_to_i05_turn
 e206_to_e742_upper e20_to_ex5_tie e227_to_e335_child e232_to_e493_land e239_to_e506_start e259_to_i38_budget e289_to_f80_f31_ten e343_to_e695_law
 e409_to_h50_bridge e426_to_f44_endv e445_to_i49_final e450_to_xi2_site e472_to_e741_even e476_to_e683_wake e477_to_f03_head e491_to_e706_join
 e499_to_e512_hit e51_to_e111_item e56_to_e57_ev e585_to_e684_depth e601_to_zh2_arm e648_to_x93_return e650_to_xv4_visit e674_to_i47_put
 e678_to_e716_rear e687_to_x04_spent e714_to_x04_gap e72_to_e76_stop e734_to_i48_rear e734_to_x03_tape e736_to_x05_slot e741_to_v11_wordall
 e742_to_v05_band e74_to_e196_spill e756_to_i22_rear e758_to_i03_fold e786_to_v10_fold e84_to_e714_step e84_to_zq_form f17_to_h93_rows i03_to_v13_slot
 i03_to_zf0_contact i10_to_v11_ice.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3i44_rear.
Import lin3e111_conv lin3e213_train lin3e216_room lin3e727_six lin3b2_rle lin3e123_tg lin3e758_meter lin3e93_sweep lin3e758_cash lin3i03_meter.
Local Opaque p4 lin3e683_rank.rank vmk vtrain vend lin3e126_foldz.vendV lin3e131_foldw.vfrzW lin3e133_foldv.vfrzV.
Theorem met_releaseR r e M n P q b (R:list run) c :
 (1<=r)%Z -> q+16<=e -> (M<=p4 (e-7))%Z ->
 metAt M n (fun s=>funding r false P q b s) (den R) c -> lin3i44_wake.measuredRearR r e n P q b R c.
Proof.
 intros Rr L U (s & W & G & t & H & A & E & X).
 exists s,W,G,t. refine (conj H (conj A (conj E _))).
 destruct (funded_low _ _ _ _ _ _ Rr H) as [D J].
 unfold meter,cash in X. rewrite D,p4_addZ in X.
 pose proof (compare_p4 (q+9) (e-7) ltac:(lia)) as Y. rewrite p4_addZ in Y.
 change (p4 2) with 16%Z in X. change (p4 9) with 262144%Z in Y.
 replace (e-5) with (S (S (e-7))) by lia. rewrite !fourS. pose proof (p4_pos q). lia.
Qed.
End lin3i44_rear.

Module lin3i02_room.
Import List lin3d25_comp lin3d27_death lin3e35_kap lin3e96_ind lin3e91_chain.
Local Opaque lin3e27_geo.lam2 lin3e137_cnt.cntA lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend lin3e93_sweep.p4.
Lemma room_gap m (a:nat) gd d :
 (lin3e206_toll.credit m+d<=Z.of_nat a)%Z -> (lin3e91_chain.thrD m<=Z.of_nat a)%Z ->
 (Z.of_nat gd=lin3e91_chain.gfar (S m) (lin3e96_ind.Fb0of m (N.of_nat a))-4
     -lin3d25_comp.Uout (P0K (S (S m)+2))-lin3d27_death.Kd (P0K (S (S m)+2)))%Z ->
 lin3e358_entry.room_after m gd d.
Proof.
 intros A T G.
 pose proof (lin3e197_guard.regular_gap m (N.of_nat a) ltac:(rewrite nat_N_Z;exact T)) as V. cbv zeta in V.
 rewrite V,nat_N_Z in G.
 intros k K. set (ka:=(S (S m)+2)%nat) in *. set (p:=P0K ka) in *.
 pose proof (lin3e206_toll.toll_ceiling _ _ (lin3e197_bounds.enabled ka 0 k ltac:(unfold ka;lia) ltac:(lia) K)) as T1.
 pose proof (proj1 (lin3e197_guard.range0 m)) as E0. unfold lin3e206_toll.credit in A. fold ka p in A. fold p in T1.
 change (0<=lin3e197_guard.minGap m)%Z in E0. lia.
Qed.
End lin3i02_room.

Module lin3v11_enter.
Import List Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e35_kap lin3e56_memo lin3e72_ind lin3f10_guard lin3e221_loop lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Theorem ice_enterG r m P q p b R (c:Q*tape) j e z :
 let u:=q+p+2 in
 lin3f10_guard.rOK r ->
 3<=m -> 8<=level m -> c0 -[tm]->+ c ->
 lin3e740_train.trainRoom P q p -> 66<=q -> lin3e626_kind.suffix lin3e626_kind.FrozenV p=den R 0inf ->
 lin3i44_wake.measuredRearR r e m P q b R c ->
 (4*Z.of_nat (lin3e56_memo.lp (lin3e72_ind.seqL m))+12<=j)%Z -> (2*Z.of_nat (lin3e56_memo.lp (lin3e72_ind.seqL (S m)))<=j)%Z ->
 (2*Z.of_nat (P0K (S (S m)+2))+2<=j)%Z -> (j+10<=Z.of_nat P)%Z ->
 P+8<=e -> q+p+3+5<=e -> S (P0K (level m))<=q+p+3 ->
 lin3e584_plan.altitude (level m) (S (level m-8))+80<=u-17 ->
 0<z -> z+7<=level m -> lin3e690_price.affordable (level m) z true u ->
 e<=lin3e584_plan.altitude (level m) (S z) ->
 exists gd (src:Q*tape), c -[tm]->+ src /\ lin3i14_entry.iceAfter m u gd src /\
  (lin3e756_wide.Wide (ic:=true)) m true u gd (gd mod 4) z lin3e756_wide.Inner src.
Proof.
 intros u Rr M K Start Room Q66 Tail At J1 J2 J3 J4 E1 E2 E3 Al Z0 Z7 Af Le.
 destruct (lin3v11_ice.ice_sweep_capG r m P q p b R c j e Rr Room Q66 Tail At J1 J2 J3 J4 E1 E2 E3)
   as (a & gd & Big & Thr & Cap & Eg & Run).
 pose proof (lin3i02_room.room_gap m a gd _ Big Thr Eg) as Rm.
 replace (q+p+3) with (S u) in Run by (unfold u;clear;lia).
 assert (Rm2:lin3e358_entry.room_after m gd (3*p4 (u-17))%Z).
 { refine (lin3i14_entry.room_less m gd _ _ _ Rm).
   assert (X:(p4 (u-17)<=p4 (q+p+3-17))%Z).
   { rewrite !lin3e93_sweep.p4_eq. apply Z.pow_le_mono_r;[clear;lia|]. unfold u. clear. lia. }
   clear - X. lia. }
 pose proof (lin3i14_entry.ice_after m u gd _ M K (progress_trans _ _ _ _ Start Run) eq_refl Rm2 Al) as After.
 assert (G:(Z.of_nat gd<=p4 (lin3e584_plan.altitude (level m) (S z)-3))%Z).
 { assert (X:(p4 (e-3)<=p4 (lin3e584_plan.altitude (level m) (S z)-3))%Z).
   { rewrite !lin3e93_sweep.p4_eq. apply Z.pow_le_mono_r;[clear;lia|]. clear - Le. lia. }
   clear - X Cap. lia. }
 exists gd. eexists. split;[exact Run|]. split;[exact After|].
 exact (lin3i14_entry.ice_wide m u gd z _ After Z0 Z7 Af G).
Qed.
End lin3v11_enter.

Module lin3i42_markers.
Import lin3e105_skel lin3e136_foldv lin3e714_reserve lin3e740_train lin3e740_end lin3e233_pass lin3e727_six lin3e93_sweep lin3e740_finish.
Local Opaque lin3e35_kap.P0K lin3e584_plan.altitude lin3e597_height.contactHeight lin3e476_step.reserve_at lin3e683_fold.countItems
 lin3e605_dispatch.inRange lin3e573_guard.nextHeight p4 lin3e608_fold.mass lin3e681_map.outDigit lin3e681_map.outGap lin3e599_paid.restored
 lin3e606_gate.LevelInv lin3e618_gap.entryGap lin3e626_kind.suffix.
Lemma read_markersR r P q p b s :
 (1<=r)%Z -> trainRoom P q p -> funding r false P q b s ->
 exists a,vsweepV s (finalItems P p)=Some a /\
 margin r (p4 P) KV 1 (endSize q p) (rN (N.of_nat (finishPay P))) a.
Proof.
 intros Rr Room H. destruct (tail_end r P q p b s Rr Room H) as (a & E & A).
 exists a. split;[|exact A].
 change (match vobj s (lastObj p (finishPay P)) with |Some x=>Some x |None=>None end=Some a).
 rewrite E. reflexivity.
Qed.
End lin3i42_markers.

Module lin3v11_markers.
Import lin3e476_entries lin3e123_tg lin3e105_skel lin3e684_sweep lin3e111_marg lin3e714_reserve lin3e714_train lin3e707_cost lin3e740_test
 lin3e93_sweep.
Local Opaque lin3e35_kap.P0K lin3e584_plan.altitude lin3e597_height.contactHeight lin3e476_step.reserve_at lin3e683_fold.countItems
 lin3e605_dispatch.inRange lin3e573_guard.nextHeight p4 lin3e608_fold.mass lin3e606_gate.LevelInv lin3e618_gap.entryGap lin3e626_kind.suffix.
Lemma marker_testG_cap r m T P u b a :
 (1<=r<=1073741824)%Z -> 128<=P -> 64<=u -> u<=limit P -> paidEnd m u ->
 lin3xs6_rel.margin r (p4 P) KV 1 u b a ->
 exists I,endTests m T I u false a.
Proof.
 intros Rr L Q U D A.
 destruct (lin3xs6_rel.bounds r (p4 P) KV 1 u b a ltac:(lia) (big_price P L) (small_cost P u L U) A)
   as (t & M & B & C).
 destruct a as [[[k hd] j] I]. destruct A as [(-> & Len & -> & _) _].
 destruct hd as [|h [|i l]];cbn in Len;try discriminate.
 destruct M as [V M]. cbn [zl] in C. change (keep KV (p4 P)) with (256*p4 P)%Z in C.
 assert (Y:(256*p4 (u-16)<=p4 u)%Z).
 { replace 256%Z with (4^4)%Z by reflexivity.
   rewrite !p4_eq,<-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia. }
 pose proof (BQ_ge u). pose proof (big_price P L).
 assert (0<p4 (u-16))%Z by (rewrite p4_eq;apply Z.pow_pos_nonneg;lia).
 assert (Y2:(65536*p4 (u-16)<=p4 u)%Z).
 { replace 65536%Z with (4^8)%Z by reflexivity.
   rewrite !p4_eq,<-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia. }
 assert (Y3:(p4 u=4294967296*p4 (u-16))%Z).
 { replace 4294967296%Z with (4^16)%Z by reflexivity.
   rewrite !p4_eq,<-Z.pow_add_r by lia. f_equal. lia. }
 assert (Y4:(4*Z.of_nat (u-16)+5<=p4 (u-16))%Z).
 { rewrite p4_eq. replace (u-16) with (3+(u-19)) by lia. generalize (u-19). intro k0.
   induction k0 as [|k0 IH];[cbn;lia|].
   replace (Z.of_nat (3+S k0)) with (Z.succ (Z.of_nat (3+k0))) by lia. rewrite Z.pow_succ_r by lia. lia. }
 unfold paidEnd in D. exists I. apply endsM;[exact V|rewrite p4S';lia|].
 rewrite <-reserve_false,p4S'.
 assert (C2:forall z:Z,(z<=r*(t-256*p4 P) -> 0<z -> z<=1073741824*(t-256*p4 P))%Z) by (intros z Z1 Z2;nia).
 destruct h as [|[|h]];try lia;
   change (Z.of_nat 0) with 0%Z in M;change (Z.of_nat 1) with 1%Z in M;
   pose proof (C2 _ C ltac:(lia));lia.
Qed.
Lemma marker_testG r m T P u b a :
 (1<=r<=r)%Z -> 128<=P -> 64<=u -> u<=limit P -> paidEnd m u ->
 margin r (p4 P) KV 1 u b a ->
 exists I,endTests m T I u false a.
Proof. intros (R & _) L Q U D F. exact (marker_testG_cap 1073741824 m T P u b a ltac:(lia) L Q U D (lin3xs6_rel.marginF_cap r (p4 P) KV 1 u b a R F)). Qed.
End lin3v11_markers.

Module lin3v11_train.
Import lin3r_rules lin3e221_loop lin3e584_plan lin3e683_rank lin3e683_fold lin3e608_fold lin3e681_map lin3e626_kind lin3b2_rle lin3e136_foldv
 lin3e684_advance lin3e714_train lin3e740_train lin3e740_end lin3e721_restore lin3e740_test lin3e740_finish lin3e757_bound lin3e756_wide
 lin3e618_counter lin3e769_width.
Local Opaque lin3e35_kap.P0K altitude lin3e597_height.contactHeight lin3e476_step.reserve_at countItems lin3e605_dispatch.inRange
 lin3e573_guard.nextHeight lin3e93_sweep.p4 outDigit outGap lin3e599_paid.restored lin3e606_gate.LevelInv lin3e618_gap.entryGap suffix.
Theorem markers_allG r early m z j P q p b R c :
 let k:=level m in let u:=endSize q p in
 (1<=r<=r)%Z ->
 8<=k -> 1<=z -> k-8<=z -> altitude k z+100<=q ->
 trainRoom P q p -> paidEnd m u ->
 c0 -[tm]->+ c -> suffix DeathTrain p=den R 0inf ->
 sweepRoom m j early false u P -> lin3i44_wake.measuredRearR r (upperLimit k j early) m P q b R c ->
 exists dst T I,c -[tm]->+ dst /\ afterSweep m false u T I dst /\
 Wide m false u (outGap m false u T I) (outDigit false T I) j (outputRoute j early) dst.
Proof.
 intros k u Rr K Z0 A Y Room D Start Tail Bound (s & W & G & t & F & H & E & Cap).
 destruct (lin3i42_markers.read_markersR r _ _ _ _ _ ltac:(lia) Room F) as (a & V & Good).
 pose proof (marker_length P q p Room) as ML.
 destruct Room as (L & B & Q & U).
 assert (X:u<=limit P) by (unfold u,endSize,limit in *;rewrite Nat.pow_2_r in U|-*;(clear - B K L U k u;nia)).
 set (T:=mass s W G t (ilenV (finalItems P p))).
 destruct (lin3v11_markers.marker_testG r m T P u _ a Rr ltac:(clear - B L;lia) ltac:(unfold u,endSize;(clear - L Y k;lia)) X D Good) as (I & Tests).
 assert (J:q<=rank s).
 { destruct s as [[[kk hd] y] val]. destruct F as [(_ & _ & -> & _) _]. cbn [rank]. lia. }
 assert (Eq:c=counted m s W G t (itemsV (finalItems P p))).
 { unfold counted in *. rewrite E,<-Tail.
   rewrite <-(proj1 (rear_matches p _ _ (trainItem p (finishPay P)))). reflexivity. }
 destruct (rank_return m z (finalItems P p) s W G t a false u I c K Z0 A ltac:(unfold k in Y;lia) Start Eq H V Tests)
   as (dst & Path & End).
 exists dst,T,I. split;[exact Path|]. split;[exact End|].
 pose proof (proj2 (rank_gate m z (finalItems P p) s W G t a false u I K Z0 A
   ltac:(unfold k in Y;(clear - J Y;lia)) H V Tests)) as Gate.
 refine (span_all m j early false u P T I dst Bound _ (gate_counter _ _ _ _ _ _ Gate) End).
 exact (paid_length P (upperLimit k j early) (span s W G t) _ (scale_room m j early _ _ _ Bound) Cap ML).
Qed.
End lin3v11_train.

Module lin3v11_zone.
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e227_upper lin3e525_tick lin3e714_train lin3e727_six lin3e105_skel lin3f10_guard lin3f27_link
 lin3e51_wakef lin3h97_link lin3h100_zone lin3i42_link lin3e739_pay lin3e572_start lin3i03_meter lin3i03_zone lin3i44_tape.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper
 lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
Theorem met_top_rearG M n r T gs y g u (R:list run) c q b :
 let p:=2*T+3 in let C:=Pnx T in let qe:=q+length gs+3*T+9 in let gl:=Z.to_N (u-tollL C) in
 rOK r -> rOK (r+2) -> 128<=T -> Forall (between T T) gs ->
 between T (2*T+6) y -> (rN y=1 \/ rN y=3) -> bchk p g=true -> between T (Pnx T) (g-bneed p) ->
 rN (g-bneed p)=3 ->
 64<=q -> Z.to_nat (r-536870912)+(T+40)<=q+length gs -> q+length gs+3*T+12<=limit T ->
 lin3v11_loose.looseRoomG (r+2) C qe -> looseBand C gl ->
 atGM M n r T (F1,b) q (runsZ T ((gs++[sixGap T],Some y,Some g)::singleton C u) R) c ->
 exists dst,c -[tm]->* dst /\ metAt M n (fun s=>funding (r+2+1) false (PEof C) (qe+C+3) (rN gl) s) (den R) dst.
Proof.
 intros p C qe gl R0 R2 L Gs Yb Yr Chk Wb Wr Q Q2 U Room Band At.
 assert (St:forall s,stateG r T (F1,b) q s -> exists ob len e,StepM s ob len e /\ funding (r+2) true C qe 3 e /\
   den (runsZ T ((gs++[sixGap T],Some y,Some g)::singleton C u) R) 0inf=ob (den (runsZ C (singleton C u) R) 0inf)).
 { intros s F. unfold stateG in F. cbn [fst snd fK sH] in F.
   destruct (entry_pair r T gs y g q b s R0 R2 L Gs Yb Yr Chk Wb Q Q2 U F) as (o & l & e & Run & V & D).
   fold p in V. rewrite Wr in V.
   exists o,l,e. split;[exact Run|]. split;[exact V|]. rewrite <-D. reflexivity. }
 destruct (met_step M n _ _ _ _ c St At) as (mid & Run1 & Sc).
 destruct (lin3v11_loose.met_read_looseG M n (r+2) C qe u R mid Room Band Sc) as (dst & Run2 & Rear).
 exists dst. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|exact Rear].
Qed.
End lin3v11_zone.

Module lin3v11_rear.
Import lin3e20_zone lin3e41_tow lin3e221_loop lin3e584_plan lin3e584_row lin3e626_kind lin3b2_rle String lin3e756_step lin3e769_width lin3e93_sweep.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Notation nextAt := lin3i22_rear.nextAt.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e787_stop.chooseStop lin3e699_pin.measured lin3e786_test.secondOK
 lin3e696_law.rootCase lin3e716_rise.rootRear.
Lemma kind_nextA (r:Z) M n i early (B:lin3e756_step.sizes) (R:list run) Pc qf b (c:Q*tape) :
 (1<=r<=r)%Z -> lin3i08_kind.endKind n i early B R Pc qf ->
 (M<=p4 (lin3e769_width.upperLimit (level (S n)) i early-7))%Z -> c0 -[L3]->+ c ->
 lin3i03_meter.metAt M (S n) (fun s=>lin3e727_six.funding r false Pc qf b s) (den R) c ->
 exists dst,c -[L3]->+ dst /\ nextAt n i early B dst.
Proof.
 intros Rr (Q & p & Room & [(N & Pay & Fund & Tail & Sw & Bs)|(zz & K & Z1 & Z2 & Alt & Pay & Tail & Sw & Bs)]) Cap Start At.
 - pose proof (lin3i44_rear.met_releaseR r _ M (S n) Pc qf b R c ltac:(lia) Q Cap At) as MR.
   destruct (lin3v11_wordall.word_allG r early (S n) i Pc qf p b R c Rr N Room Pay Fund Start Tail Sw MR)
     as (dst & T & I & Run & AS & Wd).
   exists dst. split;[exact Run|]. left. exists true,(lin3e741_train.bareEnd qf p),T,I. exact (conj Bs (conj AS Wd)).
 - pose proof (lin3i44_rear.met_releaseR r _ M (S n) Pc qf b R c ltac:(lia) Q Cap At) as MR.
   destruct (lin3v11_train.markers_allG r early (S n) zz i Pc qf p b R c Rr K Z1 Z2 Alt Room Pay Start Tail Sw MR)
     as (dst & T & I & Run & AS & Wd).
   exists dst. split;[exact Run|]. left. exists false,(lin3e740_train.endSize qf p),T,I. exact (conj Bs (conj AS Wd)).
Qed.
Lemma rear_kindA (r:Z) n z j i early (B:lin3e756_step.sizes) (t:bool) u r0 (R:list run) Pc qf b M (c:Q*tape) :
 (1<=r<=r)%Z -> level n=z+7 -> 3<=n -> lin3i22_rear.iceExp (S n) j ->
 lin3f29_tail.stableTail t u r0 (level n) z R -> lin3i22_rear.endArithG n z j i early B t u r0 Pc qf ->
 (M<=p4 (lin3e769_width.upperLimit (level (S n)) i early-7))%Z -> c0 -[L3]->+ c ->
 lin3i03_meter.metAt M (S n) (fun s=>lin3e727_six.funding r false Pc qf b s) (den R) c ->
 exists dst,c -[L3]->+ dst /\ nextAt n i early B dst.
Proof.
 intros Rr Ek N2 (J1 & J2 & J3) St EA Cap Start At.
 destruct St as (rho & Lo & Sz & Sf).
 cbv zeta in Sz,Sf. specialize (EA rho Lo Sz). cbv zeta in EA.
 destruct (lin3e626_kind.nextKind (lin3e626_kind.nextKind (lin3e626_kind.Swept t) r0) rho) eqn:E.
 - exact (kind_nextA r M n i early B R Pc qf b c ltac:(lia) (EA R Sf) Cap Start At).
 - exact (kind_nextA r M n i early B R Pc qf b c ltac:(lia) (EA R Sf) Cap Start At).
 - exact (kind_nextA r M n i early B R Pc qf b c ltac:(lia) (EA R Sf) Cap Start At).
 - destruct EA as (Ee & I0 & I7 & Q16 & Room & Q66 & HP & E1 & E2 & E3 & Al & Aff). subst early.
   change (lin3e769_width.upperLimit (level (S n)) i false) with (lin3e584_plan.altitude (level (S n)) (S i)) in Cap.
   pose proof (lin3i44_rear.met_releaseR r _ M (S n) Pc qf b R c ltac:(lia) Q16 Cap At) as MR.
   destruct (lin3v11_enter.ice_enterG r (S n) Pc qf _ b R c j _ i Rr ltac:(lia) ltac:(unfold level;lia) Start
     Room Q66 Sf MR J1 J2 J3 HP E1 E2 E3 Al I0 I7 Aff (le_n _)) as (gd & src & Run & After & W).
   exists src. split;[exact Run|]. right. do 2 eexists. exact (conj After W).
Qed.
Theorem top_rear_metA (r:Z) M n z w (R:list run) q b (c:Q*tape) :
 let k:=level n in let T:=dP (lin3e584_row.profile k (S z)) in let Cc:=Pnx T in
 6<=k -> z+7<=k -> (1<=r<=r)%Z ->
 lin3f49_tail.tenFull k z w ->
 64<=q -> Z.to_nat (r-536870912)+(T+40)<=q+5 -> q+5+3*T+12<=lin3e714_train.limit T -> lin3v11_loose.looseRoomG (r+2) Cc (q+5+3*T+9) ->
 lin3i44_tape.atGM M (S n) r T (lin3f27_link.F1,b) q (runsZ T w R) c ->
 exists dst bb,c -[L3]->* dst /\
  lin3i03_meter.metAt M (S n) (fun s=>lin3e727_six.funding (r+3) false (PEof Cc) (q+5+3*T+9+Cc+3) bb s) (den R) dst.
Proof.
 intros k T Cc K Z0 Rr Full Q Q2 U Room At.
 destruct (lin3i48_rear.top_fullT k z w K Z0 Full) as (gs & yy & g & uu & Ew & L128 & (Len & _ & Yb & Yr & Chk & Wb & Wr) & Gs & LB).
 fold T in Ew,L128,Yb,Chk,Wb,Wr,Gs,LB. fold Cc in Ew,LB. subst w.
 assert (R0:lin3f10_guard.rOK r) by (unfold lin3f10_guard.rOK;lia).
 assert (R2:lin3f10_guard.rOK (r+2)) by (unfold lin3f10_guard.rOK;lia).
 destruct (lin3v11_zone.met_top_rearG M (S n) r T gs yy g uu R c q b R0 R2 L128 Gs Yb (or_introl Yr) Chk Wb Wr Q
   ltac:(rewrite Len;exact Q2) ltac:(rewrite Len;exact U) ltac:(rewrite Len;exact Room) LB At) as (dst & Run & Rear).
 cbv zeta in Rear. rewrite Len in Rear. fold Cc in Rear.
 replace (r+2+1)%Z with (r+3)%Z in Rear by lia.
 exists dst. eexists. exact (conj Run Rear).
Qed.
Theorem top_nextA (r:Z) M n z j i (B:lin3e756_step.sizes) (t:bool) u r0 w (R:list run) q b (c:Q*tape) :
 let k:=level n in let T:=dP (lin3e584_row.profile k (S z)) in let Cc:=Pnx T in
 k=z+7 -> 3<=n -> (1<=r<=r)%Z ->
 lin3f49_tail.tenFull k z w -> lin3f29_tail.stableTail t u r0 k z R ->
 64<=q -> Z.to_nat (r-536870912)+(T+40)<=q+5 -> q+5+3*T+12<=lin3e714_train.limit T -> lin3v11_loose.looseRoomG (r+2) Cc (q+5+3*T+9) ->
 lin3i22_rear.iceExp (S n) j ->
 lin3i22_rear.endArithG n z j i false B t u r0 (PEof Cc) (q+5+3*T+9+Cc+3) ->
 (M<=p4 (lin3e769_width.upperLimit (level (S n)) i false-7))%Z -> c0 -[L3]->+ c ->
 lin3i44_tape.atGM M (S n) r T (lin3f27_link.F1,b) q (runsZ T w R) c ->
 exists dst,c -[L3]->+ dst /\ nextAt n i false B dst.
Proof.
 intros k T Cc Ek N4 Rr Full St Q Q2 U Room JE EA Cap Start At.
 destruct (top_rear_metA r M n z w R q b c ltac:(fold k;lia) ltac:(fold k;lia) ltac:(lia) Full Q Q2 U Room At)
   as (mid & bb & Run & Rear).
 destruct (rear_kindA (r+3) n z j i false B t u r0 R _ _ bb M mid ltac:(lia) Ek N4 JE St EA Cap
   (progress_evstep_trans _ _ _ _ Start Run) Rear) as (dst & Run2 & Nx).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run Run2)|exact Nx].
Qed.
End lin3v11_rear.

Module lin3v14_face.
Import List lin3e257_measured lin3e41_tow lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e671_law lin3e223_place lin3e35_kap lin3e504_hist
 lin3e787_site lin3e716_iter lin3e93_sweep.
Local Notation profile := lin3e584_row.profile.
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation altitude := lin3e584_plan.altitude.
Local Notation dbAt := lin3e687_row.dbAt.
Local Notation Swept := lin3e626_kind.Swept.
Local Notation nextKind := lin3e626_kind.nextKind.
Local Notation nextSize := lin3e626_kind.nextSize.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen
 lin3e594_prefix.passGaps lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lin3e699_guard.lastTurn lin3e787_visit.lastRear
 lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits.
Definition capF n i (M:Z) : Prop := (M<=p4 (lin3e769_width.upperLimit (level (S n)) i false-7))%Z.
Lemma top_any n z q' :
 let k:=level n in let T:=dP (profile k (S z)) in let Cc:=Pnx T in
 k=z+7 -> (Z.of_nat z+16<=Z.of_nat z+16)%Z -> 2*T<=q'<=16*T ->
 64<=q' /\ Z.to_nat (13+Z.of_nat z-536870912)+(T+40)<=q'+5 /\ q'+5+3*T+12<=lin3e714_train.limit T /\
 lin3v11_loose.looseRoomG (13+Z.of_nat z+2) Cc (q'+5+3*T+9).
Proof.
 intros k T Cc K Z Q. unfold Cc,T,k in *.
 destruct (lin3v05_band.top_facts (level n) z K) as (_ & HT & _ & _ & Hz & _). cbv zeta in HT,Hz.
 revert Q HT Hz. generalize (dP (profile (level n) (S z))),(P0K (level n)). intros T0 p0 Q HT Hz.
 pose proof (lin3v05_end.limit_lin T0 2 ltac:(clear - HT;lia)) as L1.
 pose proof (lin3v05_end.limit_lin (Pnx T0) 1 ltac:(unfold Pnx;clear;lia)) as L2.
 unfold lin3v11_loose.looseRoomG. unfold Pnx in *. repeat split;lia.
Qed.
Lemma end_any n z q' (t:bool) u r0 :
 let k:=level n in let T:=dP (profile k (S z)) in let Cc:=Pnx T in
 k=z+7 -> 0<=z -> 2*T<=q'<=16*T -> lin3v17_cstep.WkI n z t u ->
 lin3i22_rear.endArithG n z (jxOf n) (S z) false (Wk (S n) (S z)) t u r0 (PEof Cc) (q'+5+3*T+9+Cc+3).
Proof.
 intros k T Cc K Z Q Bin. unfold Cc,T,k in *.
 assert (LH:dbAt (level n) z+19<=u /\ u+4<=altitude (level n) (S z))
   by (destruct Bin as [Bin|(-> & v & -> & Bin)];apply lin3v05_band.inner_closed in Bin;clear - Bin;[destruct t|];lia).
 destruct LH as [Lo' Hi'].
 unfold lin3i22_rear.endArithG. cbv zeta. intros rho Rh St.
 destruct (lin3v05_end.tail_any t u r0 rho (altitude (level n) (S z)) (S (Pnx (dP (profile (level n) (S z))))) ltac:(clear - Lo';lia) Rh)
   as ((P1 & P2) & Kd). cbv zeta in P1,P2,Kd.
 set (pp:=nextSize (nextKind (Swept t) r0) (nextSize (Swept t) u (altitude (level n) (S z)) r0)
   (S (Pnx (dP (profile (level n) (S z))))) rho) in *.
 assert (Pw:u+altitude (level n) (S z)+Pnx (dP (profile (level n) (S z)))<=pp<=
   u+altitude (level n) (S z)+Pnx (dP (profile (level n) (S z)))+4) by (clear - P1 P2;lia).
 clearbody pp.
 destruct Kd as [Kd|[Kd|Kd]];rewrite Kd;cbv beta iota.
 - intros R Sf. exact (lin3v05_end.end_plain n z R q' u pp K Z Q Lo' Hi' Pw Sf).
 - intros R Sf. exact (lin3v05_end.end_train n z R q' u pp K Z Q Lo' Hi' Pw Sf).
 - exact (lin3v05_end.end_ice n z q' u pp K Z Q Lo' Hi' Pw).
Qed.
End lin3v14_face.
