(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e12_to_e17_bval e131_to_f44_vnil
 e17_to_f74_low e184_to_e227_upper e185_to_e650_third e202_to_i05_turn e20_to_ex5_tie e221_to_e613_wide e229_to_e302_slope e232_to_e493_land
 e246_to_h10_exit e246_to_i25_sizes e259_to_i38_budget e27_to_e28_merge e27_to_xv8_fall e307_to_xi2_seed e309_factors_to_numbers e30_to_e40_chk
 e318_to_e675_turn e343_to_e695_law e38_to_e579_speed e39_to_e365_tight e39_to_w08_pow e445_to_i49_final e448_to_f23_slots e450_to_xi2_site
 e477_to_f03_head e491_to_e706_join e499_to_e512_hit e516_to_e715_compare e522_to_e566_weight e547_to_h17_limit e558_to_h89_step e565_to_exv_law
 e648_to_x93_return e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e687_to_x04_spent e697_to_e698_second e713_to_e722_cap e714_to_x04_gap
 e724_to_f80_f23_bottom e732_to_v12_mid e734_to_x03_tape e735_band_to_full e735_to_xv5_poly e736_to_x05_slot e741_to_v11_wordall e742_to_v05_band
 e74_to_e196_spill e756_to_i22_rear e774_to_xf2_cut e774_to_xy4_slot2 e786_to_v10_fold e83_to_e89_tokj e84_to_e714_step e93_to_e612_life
 ex1_to_ya1_cond ex4_to_xv5_root exd_to_xx0_root exw_to_xz3_num f14_to_v16_word f17_to_h93_rows i02_to_v14_face i03_to_v13_slot i03_to_zf0_contact
 i04_to_v06_grow i04_to_x47_face i12_to_w12_guards i24_to_x05_three i47_to_v14_pinchs v15_to_x01_empty v18_to_w43_level v18_to_xf4_cut
 w12_to_w14_rootg w14_to_xf5_mark w22_to_xh1_guard w27_to_xt0_tall w41_to_xt7_root x11_to_xx1_num xd0_to_zg_restnum xf1_to_xz3_deep xi2_to_xt2_prod.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e764_keep.
Import lin3e221_loop lin3e91_chain lin3r_rules lin3e41_tow lin3e42_fast lin3e570_row lin3e636_ports lin3e551_read lin3e569_track lin3e257_forget
 lin3e38_lvl lin3e565_seed lin3e647_cut lin3e647_price lin3e627_cost lin3e565_tail lin3e39_inst lin3e650_root lin3e650_last lin3e632_row lin3e38_sz
 lin3e653_find lin3e640_quiet lin3e636_cut lin3e764_clock lin3e653_site.
Local Opaque rowFund lin3e636_base.clockState firstLoss exactRow present.
Section Start.
Variable start:nat.
Definition pinnedZ n (s:site) R dst :=
 let d:=row s in let r:=initial s in let u:=age s in let j:=marker s in
 dP d=PL (level n) (S (tier s)) /\ dlam d=lamT (tier s) /\ RegSz (dP d) /\
 failsPrice d r u /\ landsUntil d r u /\ firstLoss d r u j /\
 exists G a b t,exactRow n (Fb1R (S n)) (dateZ start s) (tier s) d r u j G a b t R dst.
Definition returnsZ n s d r m (A:visitState) :=
 forall R w c,A R m w c -> present d r m w ->
 exists dst,c -[tm]->+ dst /\ pinnedZ n s R dst.
Lemma pin_exactZ n d r i Q u j G a b t R dst :
 6<=level n -> dP d=PL (level n) (S i) -> dlam d=lamT i -> Q=stampZ start i u ->
 failsPrice d r u -> landsUntil d r u -> firstLoss d r u j ->
 exactRow n (Fb1R (S n)) Q i d r u j G a b t R dst ->
 pinnedZ n (Site i d r u) R dst.
Proof.
 intros K P L E F B J T. unfold pinnedZ,marker,dateZ. cbn [row tier initial age].
 rewrite (lost_eq _ _ _ _ J),<-E. split;[exact P|]. split;[exact L|].
 split;[rewrite P;exact (proj1 (regA_PL (level n) (S i) ltac:(lia)))|].
 split;[exact F|]. split;[exact B|]. split;[exact J|]. exists G,a,b,t. exact T.
Qed.
Lemma pin_changeZ n d r i Q m u s A :
 6<=level n -> dP d=PL (level n) (S (S i)) -> dlam d=lamT (S i) -> timedZ start (S i) Q ->
 capped n i Q d r m A -> returnsZ n s d r m A ->
 u<=m -> (u<m -> failsPrice d r u /\ landsUntil d r u) ->
 returnsZ n (update s (S i) d r m u) d r u A.
Proof.
 intros K P L T V O U H. unfold update.
 destruct (Nat.ltb_spec u m) as [B|B].
 - destruct (H B) as [F Y]. intros R w c S0 [Z0 _].
   destruct (ledger_shape _ _ _ _ _ _ Z0) as (G & a & b & t & W & _). subst w.
   destruct (visit_cutoff n i Q A m d r u G a b t R c (proj1 V) B S0 F Y)
     as (j & (J & dst & Run & End) & _).
   exists dst. split;[exact Run|]. exact (pin_exactZ _ _ _ _ _ _ _ _ _ _ _ _ _ K P L (time_eq start _ _ u T) F Y J End).
 - assert (u=m) by lia. subst u. exact O.
Qed.
Definition trackedZ n s i Q d r m A :=
 capped n i Q d r m A /\ returnsZ n s d r m A.
Theorem narrowZ n s i Q d r m A h u :
 6<=level n -> dP d=PL (level n) (S (S i)) -> dlam d=lamT (S i) -> timedZ start (S i) Q ->
 trackedZ n s i Q d r m A -> rowRules d r h -> priceStop d r m u ->
 0<u -> (dlo d<=r)%Z ->
 trackedZ n (update s (S i) d r m u) i Q d r u A.
Proof.
 intros K P L T [V O] (D & Pos & _ & _ & Land) (U & E & B) N Low.
 assert (J:u<m -> failsPrice d r u /\ landsUntil d r u).
 { intro I. assert (F:failsPrice d r u).
   { split;[exact D|]. split;[exact Pos|]. split;[exact N|].
     split;[exact (conj Low (B (u-1) ltac:(lia)))|lia]. }
   exact (conj F (Land _ F)). }
 split;[|exact (pin_changeZ n d r i Q m u s A K P L T V O U J)].
 destruct (Nat.eq_dec u m) as [->|Y];[exact V|].
 destruct (J ltac:(lia)) as [F W]. exact (first_cut _ _ _ _ _ _ _ u (proj1 V) ltac:(lia) F W).
Qed.
Lemma pin_residualZ n s d r A m j R z c :
 flatVisits (dP d) (rowIn d r) m A -> returnsZ n s d r m A ->
 j<=m<=j+3 -> (forall i,j<=i<m -> rowFund d r i) ->
 present d r j z -> phaseR (visible z)=0 -> A R j z c ->
 exists dst,c -[tm]->+ dst /\ pinnedZ n s R dst.
Proof.
 intros Flat Stop J F P V H. destruct (Nat.eq_dec j m) as [->|N].
 - exact (Stop _ _ _ H P).
 - destruct (quiet_steps d r j (m-j) z (fun i W=>F i ltac:(lia)) P ltac:(lia))
     as (w & Run & End & _).
   destruct (Flat R j z c (m-j) false 0 w ltac:(lia) ltac:(lia) H Run)
     as (mid & Move & Next).
   replace (j+(m-j)) with m in End,Next by lia.
   destruct (Stop _ _ _ Next End) as (dst & Path & Out).
   exists dst. exact (conj (progress_trans _ _ _ _ Move Path) Out).
Qed.
Lemma pin_callerZ n s ds d r m f y :
 let j:=thirdLength m in
 9<=m -> hasLimit n ds d r m ->
 returnsZ n s d r m (callerState n ds d r) ->
 (forall i,thirdDate j<=i<m -> rowFund d r i) ->
 returnsZ n s f y j (callerState n (ds++[(d,r)]) f y).
Proof.
 intros j M [V _] Stop F R w c (v & B & C & Y) _.
 destruct (last_caller _ _ _ _ _ _ _ _ _ _ C) as (z & H & P & E & _).
 rewrite clock_snoc in B,Y.
 apply (pin_residualZ n s d r _ m (thirdDate j) R z c (proj1 V) Stop (third_tail m M) F P ltac:(rewrite E;reflexivity)).
 exists v. exact (conj B (conj H Y)).
Qed.
End Start.
End lin3e764_keep.

Module lin3xs4_roots.
(* The root as a part of a level step, one instance for each case: first, empty, extra, occupied. RootLaw / RootLawB say what the stop will read, RootOK
   that the root can be walked, at both visit counts. *)
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e668_law lin3e670_initial lin3e695_law lin3e41_tow lin3e221_loop lin3r_rules lin3b2_rle
 lin3e20_zone lin3e699_guard lin3e671_law lin3e786_switch lin3e223_place lin3e35_kap lin3e705_end lin3e504_hist lin3e137_cnt lin3e787_site
 lin3e716_iter.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation botG := lin3i42_link.botG.
Local Notation siteR := lin3xs4_stop.siteR.
Local Notation rootD := lin3xs4_product.rootD.
Local Notation mkRoot := lin3xs4_product.mkRoot.
Local Notation rearOf := lin3xs4_product.rearOf.
Local Notation RootOK := lin3xs4_product.RootOK.
Local Notation slots := lin3e720_land.slots.
Local Notation vis := lin3xs4_parts.Vis.
Local Notation RootLaw := lin3xs4_parts.RootLaw.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e712_rest.previousGaps secondToll lin3f01_enter.trainRuns
 lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Transparent lin3e787_seed.seedAt lin3xi2_rear.lastRearB lin3xi2_seed.seedB lin3v15_empty.emptySlot.
Section Roots.
Variables (n0 z:nat).
(* the same for the arrival with one bare gap (unpaid second row at 0 mod 4) *)
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Local Notation P := (upperP k).
Definition RootLawB (R:rootD) : Prop := forall B c,lin3xi2_seed.atRootB n B c -> exists dst,c -[tm]->+ dst /\ siteR n (rearOf n0 R B) dst.
Definition firstR (f:lin3f27_link.front) : rootD := mkRoot C (mk2 C) None (slots k C) f.
Definition extraR (f:lin3f27_link.front) : rootD := mkRoot (S C) (mk2 C) (Some (lin3x47_root.fullPay k)) (slots k C) f.
Definition voidR (f:lin3f27_link.front) : rootD := mkRoot (S C) (S (mk2 C)) None (lin3v15_empty.emptySlot k) f.
Definition occR (f:lin3f27_link.front) : rootD := mkRoot (S C) (mk2 (S C)) None (slots k (S C)) f.
Hypothesis Kz : k=z+7.
Lemma k7 : 6<=k. Proof. clear - Kz. lia. Qed.
Lemma bottomB_slots B : lin3xi2_seed.bottomB k B=lin3e729_slots.slotRuns P (slots k C) B.
Proof. unfold lin3xi2_seed.bottomB,lin3e716_fields.originalRear,lin3e729_slots.slotRuns. cbv zeta. destruct (slots k C) as [[[a G] x] b]. reflexivity. Qed.
Theorem first_law f : lin3e695_law.rootFirst k C -> RootLaw n0 C (firstR f) /\ RootLawB (firstR f).
Proof.
 intro F. split.
 - intros U c At. destruct (lin3e787_site.root_site n U c k7 (or_introl F) At) as (dst & Run & S0). exists dst. split;[exact Run|].
   pose proof (lin3xs4_stop.site_ordinary n U dst S0) as S1. rewrite (lin3i08_join.first_rear k U F),lin3i08_join.bottom_slots in S1. exact S1.
 - intros B c At. destruct (lin3xi2_site.root_siteB n B c k7 (or_introl F) At) as (dst & Run & S0). exists dst. split;[exact Run|].
   pose proof (lin3xs4_stop.site_zero n B dst S0) as S1. rewrite (lin3xi2_step.first_rearB k B F) in S1. exact S1.
Qed.
Theorem extra_law f : ~lin3e695_law.rootFirst k C -> lin3e696_last.rootFull k C -> RootLaw n0 C (extraR f) /\ RootLawB (extraR f).
Proof.
 intros NF Fu. split.
 - intros U c At. destruct (lin3e787_site.root_site n U c k7 (or_intror (or_introl Fu)) At) as (dst & Run & S0). exists dst. split;[exact Run|].
   pose proof (lin3xs4_stop.site_ordinary n U dst S0) as S1. unfold lin3e787_visit.lastRear,lin3e787_seed.seedAt in S1. cbv zeta in S1.
   destruct (lin3e787_seed.first_dec k C) as [X|_];[contradiction|]. destruct (lin3e787_seed.full_dec k C) as [_|X];[|contradiction].
   rewrite lin3i08_join.bottom_slots in S1. exact S1.
 - intros B c At. destruct (lin3xi2_site.root_siteB n B c k7 (or_intror (or_introl Fu)) At) as (dst & Run & S0). exists dst. split;[exact Run|].
   pose proof (lin3xs4_stop.site_zero n B dst S0) as S1. unfold lin3xi2_rear.lastRearB,lin3xi2_seed.seedB in S1. cbv zeta in S1.
   destruct (lin3e787_seed.first_dec k C) as [X|_];[contradiction|]. destruct (lin3e787_seed.full_dec k C) as [_|X];[|contradiction].
   rewrite bottomB_slots in S1. exact S1.
Qed.
Theorem void_law f : lin3e670_initial.rootEmpty k C -> RootLaw n0 C (voidR f) /\ RootLawB (voidR f).
Proof.
 intros E. destruct (lin3v15_empty.empty_not_first k C k7 E) as [NF NU]. split.
 - intros U c At. destruct (lin3e787_site.root_site n U c k7 (or_intror (or_intror E)) At) as (dst & Run & S0). exists dst. split;[exact Run|].
   pose proof (lin3xs4_stop.site_ordinary n U dst S0) as S1. unfold lin3e787_visit.lastRear,lin3e787_seed.seedAt in S1. cbv zeta in S1.
   destruct (lin3e787_seed.first_dec k C) as [X|_];[contradiction|]. destruct (lin3e787_seed.full_dec k C) as [X|_];[contradiction|].
   unfold voidR,lin3xs4_product.rearOf,lin3xs4_product.baseOf,lin3v15_empty.emptySlot. cbn [lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rPay lin3xs4_product.rSv]. cbv zeta.
   destruct (slots k C) as [[[a G] x] b]. exact S1.
 - intros B c At. destruct (lin3xi2_site.root_siteB n B c k7 (or_intror (or_intror E)) At) as (dst & Run & S0). exists dst. split;[exact Run|].
   pose proof (lin3xs4_stop.site_zero n B dst S0) as S1. unfold lin3xi2_rear.lastRearB,lin3xi2_seed.seedB in S1. cbv zeta in S1.
   destruct (lin3e787_seed.first_dec k C) as [X|_];[contradiction|]. destruct (lin3e787_seed.full_dec k C) as [X|_];[contradiction|].
   unfold voidR,lin3xs4_product.rearOf,lin3xs4_product.baseOf,lin3v15_empty.emptySlot. cbn [lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rPay lin3xs4_product.rSv]. cbv zeta.
   destruct (slots k C) as [[[a G] x] b]. exact S1.
Qed.
Hypothesis P64 : (64<=lin3e83_law.pK k)%Z.
Hypothesis Big : 2*(8*k+64)<=C.
Lemma markQ : 0<wideMarker d r q. Proof. exact (lin3w23_marker.last_marker k k7 P64). Qed.
Theorem first_root f mm : lin3e695_law.rootFirst k C -> botG (FE,3) (slots k C)=(f,3) -> vis n0 mm -> RootOK n0 mm (firstR f).
Proof.
 intros F Fr V. destruct (lin3v13_root.root_layersV k k7 markQ F) as (Cq & _).
 split;[split;[cbn;clear;lia|intro X;exfalso;exact (X eq_refl)]|]. split;[exact Cq|]. split;[exact (lin3v10_fold.marker_half C)|]. split;[exact Fr|]. split;[exact I|].
 intros fr lo hi Nf Lo Hi. rewrite <-(lin3i08_join.root_scale k) in Lo,Hi. destruct V as [->|(-> & Pos)].
 - exact (proj2 (lin3v15_root.root_guard_any k fr lo hi k7 F Big markQ Nf Lo Hi)).
 - exact (proj2 (lin3z01_wide.first_guard2 k fr lo hi k7 F Big markQ Pos Nf Lo Hi)).
Qed.
Theorem extra_root f mm : ~lin3e695_law.rootFirst k C -> lin3e696_last.rootFull k C -> botG (FE,3) (slots k C)=(f,3) -> vis n0 mm -> RootOK n0 mm (extraR f).
Proof.
 intros NF Fu Fr V. destruct (lin3x47_root.full_layers k k7 markQ NF Fu) as (Cq & _).
 split;[split;[cbn;clear;lia|intros _;reflexivity]|]. split;[exact Cq|].
 split;[cbn [lin3xs4_product.rU lin3xs4_product.rH extraR];refine (Nat.le_trans _ _ _ (lin3v10_fold.marker_half C) _);apply Nat.add_le_mono_r;apply Nat.Div0.div_le_mono;clear;lia|]. split;[exact Fr|]. split.
 { intros y Y. rewrite <-(lin3i08_join.root_scale k) in Y|-*. exact (lin3x47_root.full_ends k y k7 NF Fu Y). }
 intros fr lo hi Nf Lo Hi. rewrite <-(lin3i08_join.root_scale k) in Lo,Hi. destruct V as [->|(-> & Pos)].
 - exact (proj2 (proj2 (lin3x47_root.full_guardV k fr lo hi k7 NF Fu Big markQ Nf Lo Hi))).
 - exact (proj2 (proj2 (lin3xf1_root.full_guard2 k fr lo hi k7 NF Fu Big markQ Pos Nf Lo Hi))).
Qed.
Theorem void_root f mm : lin3e670_initial.rootEmpty k C -> botG (FE,3) (lin3v15_empty.emptySlot k)=(f,3) -> vis n0 mm -> RootOK n0 mm (voidR f).
Proof.
 intros E Fr V. destruct (lin3v15_empty.empty_layers k k7 markQ E) as (Cq & _).
 assert (Hh:S (mk2 C)<=S C/2+1).
 { destruct E as [Ev _]. rewrite (lin3v15_empty.mk_even C Ev). pose proof (Nat.div_mod C 2 ltac:(lia)). pose proof (Nat.div_mod (S C) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (S C) 2 ltac:(lia)). clear - H H0 H1 Ev. lia. }
 split;[split;[cbn;clear;lia|intro X;exfalso;exact (X eq_refl)]|]. split;[exact Cq|]. split;[exact Hh|]. split;[exact Fr|]. split;[exact I|].
 intros fr lo hi Nf Lo Hi. rewrite <-(lin3i08_join.root_scale k) in Lo,Hi. destruct V as [->|(-> & Pos)].
 - exact (proj1 (proj2 (proj2 (lin3v15_empty.empty_guard k fr lo hi k7 E Big markQ Nf Lo Hi)))).
 - exact (proj1 (proj2 (proj2 (lin3x01_empty.empty_guard2 k fr lo hi k7 E Big Pos Nf Lo Hi)))).
Qed.
(* the occupied root: contact at most 5.5 of 4^P for one visit, at most 4 of 4^P for two *)
Definition occFront (f:lin3f27_link.front) : Prop := C mod 4=1 /\ f=F1 \/ C mod 4=3 /\ f=FE.
End Roots.
End lin3xs4_roots.

Module lin3xv1_margin.
(* The margin between the root date and the last turn: rootDate k + 10 <= lastTurn k at every level k >= 6. *)
Import lin3e27_geo lin3e38_k2 lin3e38_fin lin3e83_law lin3e223_place lin3e257_measured lin3e309_factors lin3e504_hist lin3e546_gate lin3e547_product
 lin3e555_order lin3e573_order lin3e669_origin lin3e671_law lin3e9_unit lin3w13_rootg lin3e227_upper.
Local Open Scope Z_scope.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque pK Yq lin3e671_law.rootDate lin3e699_guard.lastTurn.
Lemma lam_pos a : 0<=a -> 0<lam2^a.
Proof. intro H. apply Z.pow_pos_nonneg;[reflexivity|exact H]. Qed.
Lemma yq_pos k : 0<Yq k 20 5.
Proof. rewrite lin3exd_stop.Yq_closed. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia)). lia. Qed.
Lemma mu_big10 a : 400<=a -> 160*1021*256*1021*lam2^13*68317413375*2^32*lam2^a<(muL lam2)^a.
Proof.
 intro A. assert (E:3^a*lam2^a<=(muL lam2)^a).
 { rewrite <-Z.pow_mul_l. apply Z.pow_le_mono_l. split;[vm_compute;discriminate|vm_compute;discriminate]. }
 assert (B:3^400<=3^a) by (apply Z.pow_le_mono_r;lia).
 assert (N:160*1021*256*1021*lam2^13*68317413375*2^32<3^400) by (vm_compute;reflexivity).
 pose proof (Z.lt_le_trans _ _ _ N B) as NB. clear N B. eapply Z.lt_le_trans;[|exact E]. clear E. apply Z.mul_lt_mono_pos_r;[apply lam_pos;clear - A;lia|exact NB].
Qed.

Theorem root_margin10 k : (6<=k)%nat -> (rootDate k+10<=lastTurn k)%nat.
Proof.
 intro K. destruct (Nat.le_gt_cases (rootDate k+10) (lastTurn k)) as [H|H];[exact H|exfalso].
 destruct (lin3e699_bound.turn_spec k K) as (_ & Bad & _). unfold lin3e699_guard.turnsOK in Bad. apply Z.ltb_ge in Bad.
 destruct (lin3exg_class.rwinx_exists k K) as (a & ev & A2 & W).
 destruct (lin3exg_class.a_range k a ev K ltac:(lia) W) as (R1 & _).
 pose proof (lin3exg_class.date_of_window k a ev K ltac:(lia) W) as D.
 assert (Dn:(rootDate k<=Z.to_nat (2*a+1))%nat) by (rewrite D;destruct ev;lia).
 pose proof (lin3xv1_date.charge_mono k (lastTurn k) (Z.to_nat (2*a+10)) K ltac:(lia)) as Ch.
 assert (Pa:0<2^pK k) by (exact (lin3xv1_date.pow_pos k)).
 assert (Xp:0<lin3exf_root.XR k a) by (apply lin3exf_root.xr_pos;[exact K|lia]).
 destruct (lin3exg_class.win_periodx ev (2^pK k) (lin3exf_root.XR k a) Pa Xp W) as (W1 & _).
 unfold lin3e699_guard.charge in Ch at 2. replace (Z.of_nat (Z.to_nat (2*a+10)+2)) with (a+a+12) in Ch by lia.
 unfold lin3exf_root.XR,lin3e697_power.paired in W1. rewrite Z.pow_mul_l in W1.
 rewrite !Z.pow_add_r in Ch by lia.
 pose proof (mu_big10 a ltac:(lia)) as M.
 pose proof (yq_pos k) as Y. pose proof (lam_pos a ltac:(clear - R1;lia)) as P.
 assert (E1:1<=4*lin3exg_edge.Ex) by (vm_compute;discriminate).
 set (u:=(muL lam2)^a) in *. set (v:=lam2^a) in *. set (Y0:=Yq k 20 5) in *. set (AA:=2^pK k) in *.
 assert (Vy:0<v*Y0) by (apply Z.mul_pos_pos;assumption).
 assert (U0:0<=u*(v*Y0)) by (apply Z.mul_nonneg_nonneg;[unfold u;apply Z.pow_nonneg;vm_compute;discriminate|lia]).
 assert (S1:u*(v*Y0)<=lam2*(68317413375*2^32*AA)).
 { eapply Z.le_trans;[|exact W1]. replace (4*lin3exg_edge.Ex*(u*v*Y0)) with ((4*lin3exg_edge.Ex)*(u*(v*Y0))) by ring.
   rewrite <-(Z.mul_1_l (u*(v*Y0))) at 1. apply Z.mul_le_mono_nonneg_r;[exact U0|exact E1]. }
 assert (S2:160*1021*256*1021*lam2^13*68317413375*2^32*v*(v*Y0)<u*(v*Y0)) by (apply Z.mul_lt_mono_pos_r;assumption).
 assert (S3:lam2*(68317413375*2^32)*AA<=lam2*(68317413375*2^32)*(160*1021*256*1021*(Y0*(v*v*lam2^12)))).
 { apply Z.mul_le_mono_nonneg_l;[vm_compute;discriminate|]. eapply Z.le_trans;[exact Bad|exact Ch]. }
 replace (lam2*(68317413375*2^32)*(160*1021*256*1021*(Y0*(v*v*lam2^12)))) with (160*1021*256*1021*lam2^13*68317413375*2^32*v*(v*Y0)) in S3 by ring.
 clear - S1 S2 S3. replace (lam2*(68317413375*2^32*AA)) with (lam2*(68317413375*2^32)*AA) in S1 by ring. exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ S2 (Z.le_trans _ _ _ S1 S3))).
Qed.
Theorem root_margin3 k : (6<=k)%nat -> (rootDate k+3<=lastTurn k)%nat.
Proof. intro K. pose proof (root_margin10 k K). lia. Qed.
Theorem root_margin4 k : (6<=k)%nat -> (rootDate k+4<=lastTurn k)%nat.
Proof. intro K. pose proof (root_margin10 k K). lia. Qed.
End lin3xv1_margin.

Module lin3ya1_parts.
(* stopC n0 z : some stop leaves the root row of a pinch or fold, with visit count mm = last turn + 1, or + 2 with marker 0 still there. *)
Import lin3r_rules lin3e221_loop lin3ex1_levels lin3ya0_free lin3ya1_cond.
Local Notation StopOK := lin3xs4_stop.StopOK.
Definition stopC (n0 z:nat) : Prop := exists mm,StopOK (S n0) z mm.
End lin3ya1_parts.

Module lin3xy4_read.
(* one gap G, X <= G <= 64 * 4^(Pnx P), G = 3 mod 4, read by any register. *)
Import Individual62 lin3e9_unit lin3e9_inv lin3e16_child lin3e20_zone lin3e27_merge lin3e27_law lin3e38_sz lin3e39_sz lin3e42_fast lin3e227_upper
 lin3e229_hit lin3e237_value lin3e238_poly lin3e257_div lin3e271_full lin3e288_reserve lin3e722_cap lin3e722_gap lin3e722_price lin3e722_place
 lin3e723_intro lin3e105_skel lin3e724_tok lin3e724_save lin3e735_fee lin3e93_sweep lin3e724_poly lin3e38_lvl lin3e223_place lin3e257_measured
 lin3e504_hist lin3e669_origin lin3e715_saved lin3e221_loop lin3e671_law lin3e259_index lin3e548_cut lin3e720_land lin3e724_origin lin3e668_law
 lin3e505_pay lin3e557_fields lin3e714_train lin3e27_geo lin3e257_gate lin3i09_slots lin3e549_second lin3e549_bounds lin3e507_seq lin3e551_gap
 lin3e38_k2 lin3r_rules lin3b2_rle lin3e17_val lin3e107_cfold lin3e111_marg lin3i03_meter lin3e714_reserve lin3e735_full.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque p4 lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker BQ.
Lemma gap_read mg P G y s : lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> 512<=P -> rN G=3 -> (p4 P<=Z.of_N G<=64*p4 (Pnx P))%Z -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX 1 mg P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3i42_link.stateG (mg+1) (Pnx P) (lin3f27_link.FE,3) (y+1) e /\ forall X,den (trailRuns [G] X) 0inf=o (den X 0inf).
Proof.
 intros R0 R1 L G3 Gb Y Lim H. assert (M9:(0<=mg)%Z) by (unfold lin3f10_guard.rOK in R0;lia). set (Q:=Pnx P) in *. pose proof (lin3e707_cost.small_cost P y ltac:(lia) ltac:(unfold limit in Lim;lia)) as S0. pose proof (lin3e707_cost.small_cost P (S y) ltac:(lia) ltac:(unfold limit in Lim;lia)) as S1.
 assert (Mono:(p4 P<=p4 Q)%Z) by (apply lin3x11_debris.p4_mono;unfold Q,Pnx;lia). pose proof (lin3e714_train.big_price P ltac:(lia)) as X1.
 assert (Mk:exists a,lin3e93_sweep.vmk s G=Some a /\ lin3e714_reserve.margin (mg+1) (p4 Q) lin3e93_sweep.KE 1 (S y) (rN G) a).
 { destruct H as [H|H].
   - pose proof (lin3f23_read.lift_any mg (p4 P) Q lin3e93_sweep.KE 1 y 3 s ltac:(assumption) (lin3f27_link.p4_nonneg P) ltac:(lia) H) as H1.
     exact (lin3e714_step.bank_marker (mg+1) (p4 Q) lin3e93_sweep.KE 1 y 3 s G ltac:(clear - M9;lia) ltac:(clear - Mono Q S0;lia) ltac:(clear - Mono Q X1;lia) ltac:(unfold Q,Pnx in Y;(clear - L Y;lia)) ltac:(discriminate) H1 ltac:(cbn [lin3e123_tg.mkGc];(clear - Gb Q S0;lia)) ltac:(clear - Gb Q;lia)).
   - pose proof (lin3f23_read.lift_any mg (p4 P) Q lin3e93_sweep.KV 1 (S y) 3 s ltac:(assumption) (lin3f27_link.p4_nonneg P) ltac:(lia) H) as H1.
     exact (lin3v13_slot.rejoin_any (mg+1) (p4 Q) 1 (S y) s G ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) H1 ltac:(lia) ltac:(lia)). }
 destruct Mk as (a & E & V). rewrite G3 in V.
 do 2 eexists. exists a. split;[exact (lin3xu3_core.itemX 1 s (lin3e136_foldv.VW (lin3e131_foldw.WM G)) a E)|]. split;[replace (y+1) with (S y) by lia;exact V|]. intro X. reflexivity.
Qed.
End lin3xy4_read.
