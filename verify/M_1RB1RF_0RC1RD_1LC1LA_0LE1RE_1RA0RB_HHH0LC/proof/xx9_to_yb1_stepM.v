(* 18 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 c1_to_e25_sim c3_to_d28_climb d0_to_e12_ret d44_to_e24_end_p1 e103_to_xv8_ftr e105_to_e107_skel
 e105_to_e707_train e110_to_h08_path e111_to_e612_bound e12_to_e17_bval e131_to_f44_vnil e16_to_e16_chk e17_to_f74_low e184_to_e227_upper
 e202_to_i05_turn e20_to_ex5_tie e221_to_e613_wide e227_to_e335_child e229_to_e302_slope e229_to_e549_four e232_to_e493_land e239_to_e506_start
 e246_to_h10_exit e246_to_i25_sizes e259_to_i38_budget e267_to_e581_range e26_to_e485_digits e272_to_h69_last e27_to_e38_up e27_to_xv8_fall
 e30_to_e40_chk e313_to_e593_input e318_to_e675_turn e343_to_e695_law e38_to_e579_speed e38_to_e772_index e395_to_e761_measure e39_to_e365_tight
 e39_to_w08_pow e409_to_h50_bridge e445_to_i49_final e448_to_f23_slots e491_to_e706_join e499_to_e512_hit e51_to_e93_frz e522_to_e566_weight
 e565_to_exv_law e610_to_h07_all e645_to_x17_dig e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e678_to_e716_rear
 e679_to_e695_base e697_to_h22_four e708_to_x04_series e714_to_x04_gap e724_to_f80_f23_bottom e725_space_to_space e732_to_v12_mid e734_to_x03_tape
 e735_band_to_full e735_to_xv5_poly e736_to_x05_slot e741_to_v11_wordall e742_to_v05_band e756_to_i22_rear e766_to_xt2_walk e774_to_xf2_cut
 e775_law_to_law e775_to_xu2_fall e77_to_perf_ta e786_to_v10_fold e83_to_e89_tokj e84_to_e714_step e93_to_e612_life ex1_to_ya1_cond ex6u_to_xb1_scan
 ex6u_to_xt1_lroot ex6u_to_xt1_lscan ex6u_to_xw8_marg ex6u_to_xy2_mid ex7_to_xu3_back exd_to_xx0_root exi_to_exk_root exk_to_xt9_core exk_to_ya6_k3
 exv_to_exv_rows exv_to_xy0_read exv_to_yb1_paid exw_to_xz3_num f14_to_v16_word f17_to_h93_rows f29_to_v23_size h20_to_h30_restart h92_to_x75_band
 i03_to_v13_slot i03_to_zf0_contact i04_to_v06_grow i04_to_x47_face i12_to_w12_guards i24_to_x05_three i42_to_xy3_slot m1_to_m2_reent r13_to_r13_tlaw
 v07_to_xb8_zeron w22_to_xh1_guard w27_to_xt0_tall x06_to_xy2_step x07_to_x29_debris x11_to_xx1_num x12_to_yb7_date x28_to_ya7_exit xd0_to_zg_restnum
 xf1_to_xz3_deep xf3_to_yb1_edge1 xi2_to_xt2_prod xt6_to_yb3_reg xv4_to_ya4_high0 xv7_to_ya4_miss1 xv7_to_ya6_class xv9_to_xw4b_read xv9_to_xx3_high
 xw5_to_ya5_stops xw5_to_yb1_own xw8b_to_yb1_rest3 xx3_to_xz3_train xx3_to_xz4_read.
From L3 Require lin3yb1_root.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xx9_read.
(* The growth of a row plus its paid unit is exactly the row's growth from one date earlier: for at most u/2 markers, room hi+P+2 above is enough. *)
Import Individual62 lin3r_rules lin3b2_rle lin3e17_val lin3e20_zone lin3e41_tow lin3e51_sweepv lin3e223_place lin3e525_tick lin3e717_paid
 lin3e716_iter lin3e729_slots lin3f10_guard lin3e707_cost lin3f27_link lin3f27_fold lin3e714_step lin3h97_link lin3e93_sweep lin3e714_train
 lin3i42_link lin3i42_low lin3i03_meter lin3i44_tape lin3v11_tierows lin3v13_slot lin3v13_scan lin3v13_link lin3e727_six lin3e718_object lin3x47_link.
Local Notation endBounds := lin3e717_paid.endBounds.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4
 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Theorem row_afterPh mg d r u h m v g fr lo hi q s :
 let P:=dP d in let t:=m-u in let c:=savedCount d r u h t in
 rowGuardV mg d r u h m v (fr,3) lo (hi+P+2) -> (forall y,y<=limit P -> endBounds P y g) ->
 u<m -> h<=u/2 -> lo<=q<=hi -> fr<>FV ->
 frontS mg P fr (q+c) s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+1) (Pnx P) (botG (FE,3) v) q' e /\
  q<=q'+1 /\ q'<=q+growP d r u h m /\ q+(m-u)*(P+3)<=q'+1 /\
  forall T,den (rearAfter d r u h t (trailRuns [sixGap P] (runsA P (Some g) (slotRuns P v T)))) 0inf=obj (den T 0inf).
Proof.
 intros P t0 c0 G EB Um Hh Q Nf H. unfold rowGuardV,rowGrow,growP,midG in *. cbv zeta in G. fold P in G|-*.
 subst c0. subst t0.
 destruct (m-u) as [|a] eqn:Et;[lia|].
 assert (Es:savedCount d r u (u/2) (S a)=savedCount d r u h (S a)) by reflexivity.
 rewrite Es in G|-*.
 remember (savedCount d r u h (S a)) as c eqn:Ec.
 destruct G as (R0 & R0' & L & Ok & Gd & [Len Tg] & Gk & Nv & Bg & Lo & Hi).
 assert (Ag:gapsG (fr,3) c=(fr,3)) by (destruct c;[reflexivity|];destruct fr;[reflexivity|reflexivity|congruence]).
 rewrite Ag in *.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 specialize (Ok ltac:(lia)).
 set (fb:=match fr with F1=>true | _=>false end).
 assert (M1':funding mg fb P (q+c) 3 s).
 { unfold fb,frontS,funding in *. destruct fr;[exact H|exact H|congruence]. }
 destruct (rewind_v d r u Ok mg u h (S a) R1 (le_n u) Gd fb (q+c) s ltac:(unfold Pnx in Lo;(clear - Es L Lo P Q Um;lia))
   ltac:(fold P;(clear - Ec Es Hh Hi L P Q Um;lia)) M1') as (o2 & l2 & e2 & y & Run2 & M2 & Sz & D2).
 fold P in Sz. rewrite <-Ec in Sz.
 destruct (bottom_paid mg P v g y e2 _ R0 R0' L Bg (EB (y+P+1) ltac:(lia)) ltac:(lia) ltac:(lia) M2)
   as (o & l & e & q' & Run & M & W1 & W2 & D).
 do 3 eexists. exists q'.
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run2 Run)|].
 split;[exact M|]. split;[(clear - Et L P Sz Um W1;lia)|]. split;[lia|]. split;[lia|].
 intro T. rewrite D2,D. reflexivity.
Qed.
End lin3xx9_read.

Module lin3xx9_sweep.
(* The reading of a root row that grows by ex cells more than rowGrow at its start date (footConcG, rootFootG). This is needed where a paid unit lies
   under the root row's passes (lin3xx9_root): the row starts at S C, its growth is the growth from C, and ex = P+2. *)
Import lin3b2_rle Znumtheory Zpow_facts lin3r_rules lin3e41_tow lin3e20_zone lin3e35_kap lin3e221_loop lin3e223_place lin3ex6u_base lin3ya0_free
 lin3ya3_lstop lin3ya7_exit lin3ya7_roots lin3ya7_step lin3ya7_rest.
Local Open Scope nat_scope.
Local Notation rearAfter := lin3e716_iter.rearAfter.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation FV := lin3f27_link.FV.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
Definition footConcG (ex:nat) n CR h (Br:list run->list run) (f:lin3i42_link.gfront) mm q s : Prop :=
 exists obj len e q',lin3i03_meter.StepM s obj len e /\ lin3i42_link.stateG 10 (Pnx (upn n)) f q' e /\
  q<=q'+1 /\ q'<=q+(rowGrow (d0 n) (r0 n) CR mm+ex) /\ q+(mm-CR)*(upn n+3)<=q'+1 /\
  forall T,den (rearAfter (d0 n) (r0 n) CR h (mm-CR) (Br T)) 0inf=obj (den T 0inf).
Definition rootFootG (ex n CR h:nat) (Br:list run->list run) (f:lin3i42_link.gfront) : Prop := forall mm fr lo hi q s,
 CR<mm -> fr<>FV -> lin3x11_rowm.rowGuardM 9 (d0 n) (r0 n) CR h mm (fr,3) lo (hi+ex) -> lo<=q<=hi ->
 lin3h97_link.frontS 9 (upn n) fr (q+savedAt n CR h mm) s -> footConcG ex n CR h Br f mm q s.
Definition rootLawG (ex n m CR h:nat) (Br:list run->list run) (f:lin3i42_link.gfront) : Prop :=
 readyAt n CR h /\ h<=CR/2+1 /\ lin3e725_tag.pricesFit (d0 n) (r0 n) CR h /\
 (forall FbN ws X c,lin3w09_root.callEnd n m FbN ws X c -> exists c1,c -[tm]->* c1 /\ refusedAt n CR h (Br (rowsRuns ws X)) FbN c1) /\
 rootFootG ex n CR h Br f.
End lin3xx9_sweep.

Module lin3xx9_root.
(* The line's root whose climber pays only at the extra marker: C odd, no payment on the old markers, toll <= price of marker j = (C+1)/2 at date C. One climb past all j markers, one paid unit put under them, the root row starts at S C with j markers.
   extra_end    : the paid unit's rest is in the reader's range at every size (two-adic distance of the price from the toll, as for a row's own markers)
   extra_refusal: the way from the date C to the refusal, the paid unit below the j markers
   foot_paid    : the register reads the j markers' passes, the paid unit and the slot (lin3xx9_read.row_afterPh); growth: rowGrow at S C plus P+2, which is rowGrow at C
   law_extra    : lin3xx9_sweep.rootLawG (P+2) at CR = S C, for C = 1 and 3 mod 4. *)
Import lin3r_rules lin3b2_rle lin3e41_tow lin3e20_zone lin3e221_loop lin3e223_place.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation intact := lin3e664_solid.intact.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Local Notation freeAtT := lin3h07_young.freeAtT.
Local Notation limit := lin3e714_train.limit.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
Local Opaque lin3e227_relay.balanceAt.
Definition extraAt (n C:nat) : Prop :=
 lin3h68_root.firstOverL true (level n) C /\ C mod 2=1 /\ ~lin3h68_root.rootFirstL true (level n) C /\
 (tollL (upn n)<=valueAt (d0 n) (r0 n) C (markerAt 2 C))%Z /\ S C<lastTurnL (level n).
Section Marks.
Variables (n C:nat).
Local Notation k := (level n).
Local Notation P := (upperP (level n)).
Local Notation j := (markerAt 2 C).
Hypothesis K : 7<=k.
Hypothesis E : extraAt n C.
Lemma ov : lin3h68_root.firstOverL true k C. Proof. exact (proj1 E). Qed.
Lemma mark_half : j=S (C/2) /\ C=2*(C/2)+1 /\ S C/2=j.
Proof.
 pose proof (proj1 (proj2 E)) as O. pose proof (Nat.div_mod C 2 ltac:(discriminate)) as D. rewrite O in D.
 assert (A:(C+1)/2=S (C/2)) by (symmetry;apply (Nat.div_unique (C+1) 2 (S (C/2)) 0);lia).
 unfold lin3e259_index.markerAt. split;[exact A|]. split;[exact D|]. rewrite <-Nat.add_1_r. reflexivity.
Qed.
Lemma low_at : (valueAt (d0 n) (r0 n) C (C/2)<=AP P)%Z.
Proof.
 pose proof (proj1 (proj2 E)) as O. pose proof (proj1 (proj2 (proj2 E))) as N. apply Z.nlt_ge. intro H. apply N. right. split;[exact O|exact H].
Qed.
Lemma low_all i : i<j -> (valueAt (d0 n) (r0 n) C i<=AP P)%Z.
Proof.
 intro I. destruct mark_half as (J & Cc & _). destruct (lin3h70_root.bottom_readyL true k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V _]. pose proof V as (D & _ & Cap & _).
 exact (Z.le_trans _ _ _ (lin3e573_order.mark_order (d0 n) (r0 n) C i C (C/2) D Cap ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) low_at).
Qed.
Lemma floors i : i<=C -> (dlo (d0 n)<=valueAt (d0 n) (r0 n) C i)%Z.
Proof. intro I. exact (lin3e669_align.floor_value _ _ C i (proj1 (lin3h70_root.bottom_readyL true k (PeanoNat.Nat.lt_le_incl _ _ K))) I). Qed.
Lemma marks_ok : intact (d0 n) (r0 n) (S C) j /\ lin3e594_pass.paidSteps (d0 n) (r0 n) C j.
Proof.
 destruct mark_half as (J & Cc & _). destruct (lin3h70_root.bottom_readyL true k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V _]. pose proof V as (D & _).
 assert (Of:forall i,i<j -> (dlo (d0 n)<=valueAt (d0 n) (r0 n) C i<=AP (dP (d0 n)))%Z).
 { intros i I. exact (conj (floors i ltac:(lia)) (low_all i I)). }
 split.
 - unfold lin3e664_solid.intact,lin3e544_head.solid,lin3e594_prefix.saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by lia.
   rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
   exact (proj2 (proj2 (proj2 (proj2 (lin3e323_land.bottom_ledger k 3 ltac:(lia))))) _ (Of i ltac:(lia))).
 - intros i I. split.
   + exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 D)))) (proj1 (Of i I))).
   + exact (lin3x08_tick.bottom_landL true k C C i K ov (le_n _) ltac:(lia) (Of i I)).
Qed.
End Marks.
Section End_.
Variables (n C:nat).
Local Notation k := (level n).
Local Notation P := (upperP (level n)).
Hypothesis K : 7<=k.
Hypothesis E : extraAt n C.
Hypothesis Big : 2*(8*k+64)<=C.
Theorem extra_end y : y<=limit P -> lin3e717_paid.endBounds P y (Z.to_N (valueAt (d0 n) (r0 n) C (markerAt 2 C)-tollL P)).
Proof.
 intro Y. destruct (mark_half n C K E) as (J & Cc & _). set (j:=markerAt 2 C) in *. set (x:=valueAt (d0 n) (r0 n) C j).
 pose proof (proj1 (proj2 (proj2 (proj2 E)))) as T. fold j x in T.
 pose proof (lin3xb4_cap.plain_rootL k K) as Pl. destruct (lin3h70_root.bottom_readyL true k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V Rap]. pose proof V as (D & _).
 destruct (lin3f62_scale.exponent_room k (PeanoNat.Nat.lt_le_incl _ _ K)) as [Cap _].
 assert (Dv:(4|dlam (d0 n))%Z) by (exists 17079353344%Z;reflexivity).
 assert (Ap:8*k+64<=P) by (change P with (lin3e38_lvl.PL k 1);cbn [lin3e38_lvl.PL];unfold Pnx,lin3e35_kap.PK,lin3e35_kap.PbK in *;lia).
 destruct (lin3e726_digits.clock_digits (d0 n) (r0 n) (lin3e38_k2.c2z k) (lin3e35_kap.PbK k) j (8*k+64) C D Dv
   (fun t H=>lin3h95_scale.root_residue k t ltac:(lia) H) ltac:(lia) Cap) as [w W]. fold x in W.
 pose proof (lin3e38_lvl.regPL k 1 ltac:(lia)) as L. change (lin3e38_sz.RegSz P) in L.
 destruct (lin3e39_inst.pow4_div (8*k+64) P Ap) as [b Bq]. pose proof (lin3e38_sz.L_A P L) as G.
 assert (Sc:(192*lin3e111_marg.BQ y+Z.abs (9*Z.of_nat P+20+3*lin3e38_k2.c2z k)<=4^Z.of_nat (8*k+64))%Z) by exact (lin3h95_scale.root_scale_ok k (PeanoNat.Nat.lt_le_incl _ _ K) y Y).
 assert (Cl:(64*lin3e111_marg.BQ y<=x-tollL P)%Z).
 { unfold lin3e227_upper.tollL in *. rewrite (lin3e38_sz.UK_R P L) in *. set (M:=(4^Z.of_nat (8*k+64))%Z) in *.
   assert (E1:(3*(8*Z.of_N (lin3b1_jump.LpN P)-3*Z.of_nat P-4-x)=(32*b-3*w)*M-(9*Z.of_nat P+20+3*lin3e38_k2.c2z k))%Z) by lia.
   set (z:=(32*b-3*w)%Z) in *. assert (M0:(0<=M)%Z) by (unfold M;apply Z.pow_nonneg;lia). pose proof (lin3e123_tg.BQ_ge y) as B0.
   destruct (Z_lt_ge_dec z 0) as [Zn|Zn].
   - pose proof (Z.mul_le_mono_nonneg_r z (-1) M ltac:(lia) ltac:(lia)). lia.
   - assert (Nz:z<>0%Z) by (intro Nz;rewrite Nz in E1;lia). pose proof (Z.mul_le_mono_nonneg_r 1 z M ltac:(lia) ltac:(lia)). lia. }
 pose proof (lin3e123_tg.BQ_ge y) as B0. apply lin3e717_paid.end_form.
 - pose proof (lin3e717_cap.mark_across (d0 n) (r0 n) C (C/2) D ltac:(lia)) as Ma. rewrite <-J in Ma. fold x in Ma.
   pose proof (low_at n C E) as La. pose proof (lin3e669_align.floor_value _ _ (C-1) (C/2) V ltac:(lia)) as Fl. pose proof (proj1 (proj2 (proj2 (proj2 D)))) as D0.
   rewrite (lin3e38_sz.AP_R _ L) in La. unfold lin3e227_upper.tollL in *. rewrite (lin3e38_sz.UK_R P L) in *. rewrite lin3e93_sweep.p4_eq. lia.
 - pose proof (lin3e725_tag.plain_digit _ _ C j Pl ltac:(lia)) as Dg. fold x in Dg. pose proof (lin3e717_paid.toll_digit k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. lia.
Qed.
End End_.
(* the growth at S C plus the paid unit is the growth at C *)

Definition Brx (n C:nat) (v:lin3e257_budget.fields) (X:list run) : list run := lin3e716_rear.paidRear (d0 n) (r0 n) C (markerAt 2 C) (slotRuns (upn n) v X).
Theorem ready_extra n C : 7<=level n -> extraAt n C -> lin3ya7_exit.readyAt n (S C) (markerAt 2 C).
Proof.
 intros K E. destruct (mark_half n C K E) as (J & Cc & _).
 assert (M:markerAt 2 (S C)=markerAt 2 C).
 { rewrite J. unfold lin3e259_index.markerAt. symmetry. apply (Nat.div_unique (S C+1) 2 (S (C/2)) 1);lia. }
 rewrite <-M. exact (lin3x08_ready.ready_after n C K (proj1 E) (proj1 (proj2 E)) (proj2 (proj2 (proj2 (proj2 E))))).
Qed.
Theorem extra_refusal n C v (FbN:N) (T:list run) (post:list lev) (c:Q*tape) ws X : 7<=level n -> extraAt n C ->
 lin3e505_clock.ordinary C v -> intact (d0 n) (r0 n) C (markerAt 2 C) ->
 freeAtT n FbN T C (@lin3h15_e505_step.line true (level n) C v post) c -> runsZ (Pnx (upn n)) post T=rowsRuns ws X ->
 exists dst,c -[tm]->+ dst /\ lin3ya7_exit.refusedAt n (S C) (markerAt 2 C) (Brx n C v (rowsRuns ws X)) FbN dst.
Proof.
 intros K E O So Far W0. destruct (mark_half n C K E) as (J & Cc & _). set (j:=markerAt 2 C) in *. set (B:=slotRuns (upn n) v (rowsRuns ws X)).
 destruct (marks_ok n C K E) as (New & Steps). fold j in New,Steps. destruct (lin3h70_root.bottom_readyL true (level n) (PeanoNat.Nat.lt_le_incl _ _ K)) as [V Rap]. pose proof V as (D & _).
 pose proof (ready_extra n C K E) as RR. fold j in RR. pose proof RR as (Early & Keep & Late).
 assert (C0:0<C) by lia.
 assert (FD:lin3h05_origin.first_dateO true (level n)<=C) by exact (lin3x03_site.date_early n C K (proj1 (proj1 E)) (proj2 (proj1 E))).
 assert (W:lin3e594_prefix.saved (d0 n) (r0 n) C j=@lin3h15_e504_class.writes true (level n) C j) by (apply lin3h90_root.bottom_writesL;[clear - K;lia|exact C0]).
 assert (Old:runsZ (upn n) (@lin3h15_e505_step.line true (level n) C v post) T=trailRuns (lin3e594_prefix.passGaps (d0 n) (r0 n) C j) B).
 { unfold B. rewrite <-W0. revert O. destruct v as [[[mm G] a] b]. intro O. pose proof (proj2 O) as Y. change (mm=j) in Y. subst mm.
   unfold lin3e594_prefix.passGaps. rewrite W. unfold lin3h15_e505_step.line,lin3h15_e505_step.frame,lin3e729_slots.slotRuns.
   cbn [lin3e34_tr.lvOf lin3e20_zone.runsZ]. rewrite lin3e323_base.split_trail. reflexivity. }
 pose proof (lin3x08_tick.goes_walk _ _ _ _ B (lin3e669_place.install_any (d0 n) (r0 n) C j D So ltac:(lia) Steps (proj1 (proj2 (proj2 (proj2 E)))))) as Act.
 assert (Fr1:freeAtT n FbN B C [(lin3e594_prefix.passGaps (d0 n) (r0 n) C j,None,None)] c).
 { refine (lin3x03_site.free_split n FbN T C _ c _ _ Far _). rewrite Old. reflexivity. }
 rewrite lin3h70_root.bottom_cashL in Act by (clear - K;lia). rewrite (@lin3h15_e525_plan.amount_at true) in Act. rewrite <-lin3h07_all.free_true in Fr1.
 destruct (lin3h92_walk.walk_budgetO true n FbN B C _ c B _ FD (lin3x03_budget.budget_beforeU n C K ltac:(clear - FD;lia) ltac:(clear - Late;lia)) Fr1 Act) as (c1 & R1 & F1).
 rewrite lin3h07_all.free_true in F1. pose proof (lin3e716_rear.keep_paid (d0 n) (r0 n) C j B New) as Kp.
 pose proof (lin3x10_root.ready_any n C K (proj1 E) Late) as RA.
 destruct (lin3e716_iter.run_kept (lin3x10_root.onDate n C FbN) (d0 n) (r0 n) (S C) j _ _ c1 _ (lastTurnL (level n)) (lastTurnL (level n)-S C)
   (lin3x10_root.date_split n C FbN) (lin3x10_root.date_walks n C K RA FbN) V Rap
   (lin3e695_base.root_lined (level n) (PeanoNat.Nat.lt_le_incl _ _ K)) Keep (conj (le_n _) F1) Kp ltac:(clear - Late;lia)) as (T' & w' & dst & Run & [_ At] & [I Wd]).
 replace (S C+(lastTurnL (level n)-S C)) with (lastTurnL (level n)) in At,I,Wd by (clear - Late;lia).
 assert (LC:lin3e716_iter.savedCount (d0 n) (r0 n) (S C) j (lastTurnL (level n)-S C)=lin3e659_bound.wideMarker (d0 n) (r0 n) (lastTurnL (level n)-1)).
 { remember (lastTurnL (level n)-S C) as i eqn:Ei. destruct i as [|i];[exfalso;clear - Ei Late;lia|]. cbn [lin3e716_iter.savedCount]. f_equal. clear - Ei. lia. }
 rewrite LC in I,Wd. exists dst. split;[exact (progress_evstep_trans _ _ _ _ R1 Run)|]. exists T',w'. exact (conj At (conj I Wd)).
Qed.
Theorem foot_paid n C v : 7<=level n -> extraAt n C -> 2*(8*level n+64)<=C -> lin3i42_link.botOKG (upn n) (lin3f27_link.FE,3) v ->
 lin3xx9_sweep.rootFootG (upn n+2) n (S C) (markerAt 2 C) (Brx n C v) (lin3i42_link.botG (lin3f27_link.FE,3) v).
Proof.
 intros K E Big Sl mm fr lo hi q s Um Nf G Q F. destruct (mark_half n C K E) as (J & Cc & Hs). pose proof (extra_end n C K E Big) as En.
 assert (Gv:lin3v13_link.rowGuardV 9 (d0 n) (r0 n) (S C) (markerAt 2 C) mm v (fr,3) lo (hi+(upn n)+2)).
 { rewrite <-Nat.add_assoc. destruct G as (R0 & R1 & L & Ok & Gd & Pf & Ga & Gb & Lo & Hi). unfold lin3v13_link.rowGuardV. cbv zeta.
   split;[exact R0|]. split;[exact R1|]. split;[exact L|]. split;[exact Ok|]. split;[exact Gd|]. split;[exact Pf|]. split;[exact Ga|]. split;[exact Gb|].
   split;[|exact (conj Lo Hi)]. remember (mm-S C) as t eqn:Et. destruct t as [|t];[exfalso;clear - Et Um;lia|exact Sl]. }
 destruct (lin3xx9_read.row_afterPh 9 (d0 n) (r0 n) (S C) (markerAt 2 C) mm v _ fr lo hi q s Gv En Um ltac:(rewrite Hs;lia) Q Nf F) as (obj & len & e & q' & Run & M & A & B & L & Dn).
 exists obj,len,e,q'. split;[exact Run|]. split;[exact M|]. split;[exact A|]. split;[|split;[exact L|exact Dn]].
 revert B. unfold lin3x47_link.growP,lin3f27_link.rowGrow. rewrite Hs. change (dP (d0 n)) with (upn n). clear. lia.
Qed.
Theorem law_extra n m t0 : t0=1 \/ t0=3 -> 7<=level n -> level n<=16*m+43 -> let C:=lin3x03_mid.cutDate m t0 in extraAt n C -> 2*(8*level n+64)<=C ->
 (forall Q,Q<C -> lin3h05_origin.roomAtO true n Q) ->
 exists f,lin3xx9_sweep.rootLawG (upn n+2) n m (S C) (markerAt 2 C) (Brx n C (lin3x03_mid.cutRow n m t0)) (f,3).
Proof.
 intros T K HD C E Big Room. destruct (mark_half n C K E) as (J & Cc & Hs). assert (T3:t0<=3) by (clear - T;lia).
 assert (Lm:forall Q,Q<C -> @lin3h17_e546_gate.rootLimit true (level n) Q) by exact (proj1 (proj1 E)).
 assert (Sl:exists f,lin3i42_link.botOKG (upn n) (lin3f27_link.FE,3) (lin3x03_mid.cutRow n m t0) /\ lin3x07_lend.frontV (lin3x03_mid.cutRow n m t0)=(f,3)).
 { unfold C,lin3x03_mid.cutDate in Lm. destruct T as [->| ->];eexists;[apply (lin3x32_rootp.root_slot n m K)|apply (lin3x17_rootq.root_slot n m K)];intros Q H;apply Lm;clear - H;lia. }
 destruct Sl as (f & Sl & Fr). exists f. split;[exact (ready_extra n C K E)|]. split;[rewrite Hs;clear;lia|]. split.
 { apply (lin3ya7_roots.tags_first n C _ K);[lia|]. exact (low_all n C K E). }
 split.
 - intros FbN ws X c (T1 & post1 & Fre & Y & W2). destruct (lin3x03_root.root_quietC n m t0 T3 HD K Lm Room FbN T1 post1 c Y Fre) as (c3 & Run3 & (Far & O & _ & So)).
   assert (I0:intact (d0 n) (r0 n) C (markerAt 2 C)).
   { unfold lin3e664_solid.intact. rewrite lin3h90_root.bottom_writesL;[exact So|clear - K;lia|clear - Cc;lia]. }
   destruct (extra_refusal n C _ FbN T1 post1 c3 ws X K E O I0 Far W2) as (dst & Run4 & At).
   exists dst. split;[exact (evstep_trans _ _ _ _ Run3 (progress_evstep _ _ _ Run4))|exact At].
 - rewrite <-Fr. exact (foot_paid n C _ K E Big Sl).
Qed.
End lin3xx9_root.

Module lin3yb1_grow.
(* The growth of the line's rows. With the top dates 838, 207, 49 every date is at least Fl (k-5-i) = 52*4^(k-5-i) - 3 (lin3yb1_date.low_top), and the
   deadline of row two is m+1 <= 53.2*4^(k-5) + 2; the rows' visits past their dates telescope, so the whole growth sum growthZ is under 8 T at the
   level's own root and last turn (grow_rows). *)
Import lin3e221_loop lin3ex6u_y01h_free.
Local Open Scope Z_scope.
Local Notation Fl := lin3yb1_date.Fl.
Lemma Fl_pow e : Z.of_nat (Fl e)=52*4^Z.of_nat e-3.
Proof. induction e as [|e IH];[reflexivity|]. cbn [lin3yb1_date.Fl]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. Qed.
Lemma size_pow X i : 3*sizeZ X i+8=4^(Z.of_nat i+1)*(24*X+56).
Proof. induction i as [|i IH];[cbn [sizeZ];change (Z.of_nat 0+1) with 1;change (4^1) with 4;lia|]. cbn [sizeZ]. replace (Z.of_nat (S i)+1) with (Z.succ (Z.of_nat i+1)) by lia. rewrite Z.pow_succ_r by lia. lia. Qed.
(* one row: visits past the date, at a size W4 = 4^(i+2) W *)
Lemma one_row u l u' l' d' W4 s' : 0<=W4 -> l=4*l'+9 -> 0<=l' -> l'<=u' -> u'<=d' -> 4*d'<=u-9 -> 3*s'+8=4*W4 -> 3*d'+30<=4*W4 -> l<=u ->
 3*growB u' d' s'+(u'-l')*(4*W4+1)<=(u-l)*(W4+1)+24*W4.
Proof.
 intros W0 L L0 H1 H2 H3 Es Sm H4. unfold growB. assert (E:3*((d'-u')*(s'+3))=(d'-u')*(4*W4+1)) by (replace (3*((d'-u')*(s'+3))) with ((d'-u')*(3*s'+9)) by ring;f_equal;lia).
 assert (A:4*((d'-l')*(4*W4+1))<=(u-l)*(4*W4+1)) by (rewrite Z.mul_assoc;apply Z.mul_le_mono_nonneg_r;lia).
 assert (B:(d'-u')*(4*W4+1)+(u'-l')*(4*W4+1)=(d'-l')*(4*W4+1)) by ring.
 assert (D:4*(d'-l')<=u-l) by lia.
 assert (F:(d'-l')*(4*W4+1)<=(u-l)*(W4+1)).
 { pose proof (Z.mul_le_mono_nonneg_r _ _ W4 W0 D) as D1. replace ((d'-l')*(4*W4+1)) with (4*(d'-l')*W4+(d'-l')) by ring. replace ((u-l)*(W4+1)) with ((u-l)*W4+(u-l)) by ring. lia. }
 clear A. revert W0 E B F Es Sm. replace (3*(d'+(d'-u')*(s'+3)+3*s'+10)) with (3*d'+3*((d'-u')*(s'+3))+9*s'+30) by ring.
 generalize ((d'-u')*(s'+3)) ((d'-u')*(4*W4+1)) ((u'-l')*(4*W4+1)) ((d'-l')*(4*W4+1)) ((u-l)*(W4+1)). clear. intros. lia.
Qed.
Section Rows.
Variables (k:nat) (X:Z) (u d:nat->Z).
Local Notation W := (24*X+56).
Local Notation L i := (Z.of_nat (Fl (k-5-i))).
Hypothesis X0 : 0<=X.
Hypothesis Lo : forall i,(i+5<=k)%nat -> L i<=u i.
Hypothesis De : forall i,(i+5<=k)%nat -> u i<=d i.
Hypothesis Nx : forall i,(S i+5<=k)%nat -> 4*d (S i)<=u i-9.
Hypothesis Sm : forall i,(i+5<=k)%nat -> d i<=X.
Theorem grow_rows a : forall i,(i+a+5=k)%nat ->
 3*growS X (fun j=>u (S j)) (fun j=>d (S j)) i a<=(u i-L i)*(4^(Z.of_nat i+1)*W+1)+2*((4^(Z.of_nat (i+a)+2)-4^(Z.of_nat i+2))*W).
Proof.
 induction a as [|a IH];intros i E.
 - cbn [growS]. rewrite Nat.add_0_r,Z.sub_diag,Z.mul_0_l. pose proof (Lo i ltac:(lia)) as A. assert (P:0<=4^(Z.of_nat i+1)*W) by (apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|lia]).
   assert (0<=(u i-L i)*(4^(Z.of_nat i+1)*W+1)) by (apply Z.mul_nonneg_nonneg;lia). lia.
 - cbn [growS]. specialize (IH (S i) ltac:(lia)). replace (S i+a)%nat with (i+S a)%nat in IH by lia.
   replace (Z.of_nat (S i)+1) with (Z.of_nat i+2) in IH by lia. replace (Z.of_nat (S i)+2) with (Z.of_nat i+3) in IH by lia.
   pose proof (size_pow X (S i)) as Es. replace (Z.of_nat (S i)+1) with (Z.of_nat i+2) in Es by lia.
   assert (P2:4^(Z.of_nat i+2)=4*4^(Z.of_nat i+1)) by (replace (Z.of_nat i+2) with (Z.succ (Z.of_nat i+1)) by lia;rewrite Z.pow_succ_r by lia;reflexivity).
   assert (P3:4^(Z.of_nat i+3)=16*4^(Z.of_nat i+1)) by (replace (Z.of_nat i+3) with (Z.succ (Z.succ (Z.of_nat i+1))) by lia;rewrite !Z.pow_succ_r by lia;ring).
   assert (Pp:1<=4^(Z.of_nat i+1)) by (pose proof (Z.pow_pos_nonneg 4 (Z.of_nat i+1) ltac:(lia) ltac:(lia));lia).
   assert (Lk:L i=4*L (S i)+9) by (replace (k-5-i)%nat with (S (k-5-S i)) by lia;cbn [lin3yb1_date.Fl];lia).
   pose proof (one_row (u i) (L i) (u (S i)) (L (S i)) (d (S i)) (4^(Z.of_nat i+1)*W) (sizeZ X (S i))) as R.
   assert (Wp:W<=4^(Z.of_nat i+1)*W) by (rewrite <-(Z.mul_1_l W) at 1;apply Z.mul_le_mono_nonneg_r;[(clear - Es Lk P2 X0;lia)|exact Pp]). pose proof (Sm (S i) ltac:(clear - E Es P2 Wp X0;lia)) as S1. pose proof (Lo i ltac:(lia)) as L1. pose proof (Lo (S i) ltac:(lia)) as L2. pose proof (De (S i) ltac:(clear - E Es L1 P2 S1 Wp X0;lia)) as D2. pose proof (Nx i ltac:(clear - E Es L1 P2 S1 Wp X0;lia)) as N1.
   rewrite P2,P3 in *. specialize (R ltac:(clear - Es L1 Lk X0;lia) Lk ltac:(clear - Es L1;lia) L2 D2 ltac:(clear - Es L1 N1;lia) ltac:(clear - Es L1;lia) ltac:(clear - Es L1 S1 Wp X0;lia) L1).
   revert IH R. replace (4*4^(Z.of_nat i+1)*W+1) with (4*(4^(Z.of_nat i+1)*W)+1) by ring. generalize (4^(Z.of_nat (i+S a)+2)) (4^(Z.of_nat i+1)) (growS X (fun j=>u (S j)) (fun j=>d (S j)) (S i) a) (growB (u (S i)) (d (S i)) (sizeZ X (S i))).
   intros G p g b IH R. replace (2*((G-4*p)*W)) with (2*((G-16*p)*W)+24*(p*W)) by ring. lia.
Qed.
End Rows.
Local Close Scope Z_scope.
Local Open Scope nat_scope.
End lin3yb1_grow.

Module lin3yb1_grow3.
(* The growth sum with one more visit of every row (more_rows): what the raised deadlines add. *)
(* one more date in every row *)
Import lin3e221_loop lin3ex6u_y01h_free.
Local Open Scope Z_scope.
Lemma more_rows X u d a : 0<=X -> forall i,3*growS X u (fun j=>d j+1) i a<=3*growS X u d i a+2*((4^(Z.of_nat (i+a)+2)-4^(Z.of_nat i+2))*(24*X+56)).
Proof.
 intro X0. induction a as [|a IH];intro i.
 - cbn [growS]. rewrite Nat.add_0_r,Z.sub_diag,Z.mul_0_l. lia.
 - cbn [growS]. specialize (IH (S i)). replace (S i+a)%nat with (i+S a)%nat in IH by lia. replace (Z.of_nat (S i)+2) with (Z.succ (Z.of_nat i+2)) in IH by lia. rewrite Z.pow_succ_r in IH by lia.
   pose proof (lin3yb1_grow.size_pow X (S i)) as Es. replace (Z.of_nat (S i)+1) with (Z.of_nat i+2) in Es by lia.
   assert (Pp:1<=4^(Z.of_nat i+2)) by (pose proof (Z.pow_pos_nonneg 4 (Z.of_nat i+2) ltac:(lia) ltac:(lia));lia).
   unfold growB. replace ((d i+1-u i)*(sizeZ X (S i)+3)) with ((d i-u i)*(sizeZ X (S i)+3)+(sizeZ X (S i)+3)) by ring.
   pose proof (Z.mul_le_mono_nonneg_r 1 (4^(Z.of_nat i+2)) (24*X+56) ltac:(lia) Pp) as Q.
   revert IH Es Q. generalize (4^(Z.of_nat (i+S a)+2)) (4^(Z.of_nat i+2)) (growS X u (fun j=>d j+1) (S i) a) (growS X u d (S i) a) ((d i-u i)*(sizeZ X (S i)+3)) (sizeZ X (S i)). intros G p g1 g2 b z IH Es Q.
   replace (2*((G-4*p)*(24*X+56))) with (2*((G-p)*(24*X+56))-6*(p*(24*X+56))) in IH by ring. lia.
Qed.
Local Close Scope Z_scope.
Local Open Scope nat_scope.
End lin3yb1_grow3.

Module lin3yb1_line.
(* Arithmetic of the line level, k = level N = 1 mod 4, k >= 9. *)
(* The level N as z + 4. *)
Import lin3r_rules lin3e41_tow lin3e221_loop lin3e223_place lin3ex6u_base.
Local Opaque lin3h68_root.rootDateL.
Section Level.
Variable N : nat.
Local Notation k := (level N).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Lemma split_z : exists z,N=S (S (S (S z))) /\ 1<=z /\ k=S z+7.
Proof. exists (N-4). unfold level in *. lia. Qed.
End Level.
Lemma level_four k : 9<=k -> level (k-4)=k. Proof. unfold level. lia. Qed.
End lin3yb1_line.

Module lin3yb1_low.
(* The low root of remainder 3 of the line from its own numbers.
   merge_all : at an odd first root date over the limit the visit merges for every contact x >= 0 with 15 A <= 352 X, A = 4x + 12P + 16 (low, middle and high zone: the middle one by lin3x05_good.first_good, the high one by lin3exk_carry.retry_at_merges). *)
Import lin3e9_unit lin3e40_w4 lin3e9_inv lin3e41_tow lin3e221_loop lin3e223_place lin3e257_measured.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation chargeAt := lin3e772_index.chargeAt.
Lemma small_size k : 7<=k -> (100*(12*Z.of_nat (upperP k)+16)<=4^Z.of_nat (upperP k))%Z.
Proof.
 intro K. pose proof (proj1 (lin3e38_lvl.regPL k 1 ltac:(lia))) as B. change (lin3e38_lvl.PL k 1) with (upperP k) in B. revert B. generalize (upperP k). intros P B0. assert (B:976<=P) by lia. clear B0 K. induction B as [|j H IH];[apply Z.leb_le;vm_compute;reflexivity|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Theorem merge_all k C : let x:=valueAt (lowD k 3) (@lin3h15_e504_hist.due true k 0) C (markerAt 2 C) in
 7<=k -> lin3h68_root.firstOverL true k C -> C mod 2=1 -> (15*chargeAt (upperP k) x<=352*4^Z.of_nat (upperP k))%Z -> lin3xb1_scan.mergePriceL true k C.
Proof.
 intros x K F Odd Hi. set (d:=lowD k 3) in *. destruct (lin3h70_root.bottom_readyL true k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V _]. pose proof V as (D & Reg & _ & _). fold d in D,Reg.
 pose proof (lin3h70_root.bottom_ageL true k C K F) as Age.
 assert (MC:markerAt 2 C<=C /\ C<=2*markerAt 2 C /\ 2*markerAt 2 C<=C+1).
 { unfold lin3e259_index.markerAt. pose proof (Nat.div_mod (C+1) 2 ltac:(discriminate)) as X. pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(discriminate)) as Z.
   pose proof (Nat.div_mod C 2 ltac:(discriminate)) as Y. clear - X Y Z Odd. lia. }
 pose proof (lin3e669_align.floor_value _ _ C (markerAt 2 C) V (proj1 MC)) as X. pose proof (proj1 V) as (_ & _ & _ & LO & _). fold d in X,LO.
 assert (X0:(0<=x)%Z) by (unfold x;clear - X LO;lia).
 assert (Dg:(x mod mZ (dh d)=dc d)%Z).
 { unfold x,d. rewrite lin3h70_root.bottom_priceL by (clear - K;lia).
   exact (proj2 (@lin3h15_e504_class.marker_class true k (S C) (markerAt 2 C) ltac:(clear - K;lia) ltac:(clear - MC;lia)) ltac:(clear - MC Age;lia)). }
 change (upperP k) with (dP d) in Hi. pose proof (small_size k K) as Sm. change (upperP k) with (dP d) in Sm.
 split;[exact Odd|]. fold d x. split.
 - destruct (Z_le_gt_dec (15*chargeAt (dP d) x) (112*4^Z.of_nat (dP d))) as [L|L].
   + apply (lin3exk_carry.retry_at_merges d x D Reg Dg). split;[exact X0|]. left. exact L.
   + destruct (Z_lt_le_dec (chargeAt (dP d) x) (8*4^Z.of_nat (dP d)+3*Z.of_nat (dP d)+12)) as [H|H].
     * assert (Mi:lin3e774_residue.middle (dP d) x) by (split;[exact (Z.gt_lt _ _ L)|exact H]).
       exact (lin3v12_mid.middle_at d x D Reg Mi (lin3x05_good.first_good k x ltac:(lia) Dg Mi)).
     * apply (lin3exk_carry.retry_at_merges d x D Reg Dg). split;[exact X0|]. right. split;[exact H|exact Hi].
 - pose proof (lin3h78_wide.ap_form _ (lin3e38_lvl.regPL k 1 ltac:(lia))) as Ap. change (lin3e38_lvl.PL k 1) with (dP d) in Ap. rewrite Ap.
   unfold lin3e772_index.chargeAt in Hi. clear - Hi Sm. lia.
Qed.
End lin3yb1_low.

Module lin3xx9_cover.
(* A line level whose root pays only at the extra marker: the facts that lin3xx9_root asks for (extra_facts). *)
Import Individual62 lin3r_rules lin3e41_tow lin3e221_loop lin3e223_place.
Local Notation rootC := lin3yb1_own.rootC.
Local Notation ROOT_extra := lin3yb1_root.ROOT_extra.
Local Opaque lin3h68_root.rootDateL lin3h92_meter.measuredL lin3e83_law.pK.
Section Line.
Variable N : nat.
Local Notation k := (level N).
Local Notation C := (rootC (level N)).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Hypothesis Rx : ROOT_extra k.
Lemma extra_facts : lin3xx9_root.extraAt N C.
Proof.
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). destruct Rx as (O & Np & T). pose proof (lin3yb1_own.own_early N _ Kz K9) as Er.
 split;[exact (lin3yb1_own.own_over k ltac:(lia))|]. split;[exact O|]. split;[exact Np|]. split;[exact T|lia].
Qed.

End Line.
End lin3xx9_cover.

Module lin3xy3_read.
(* the tape cascadeBack P j at any price x at most AP, its numbers and its reading by the next pass. *)
Import Individual62 lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e525_tick lin3e659_bound
 lin3e671_law lin3e699_guard lin3e714_train lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured
 lin3e227_upper lin3xv7_num lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ tollL AP KR shortCost shortToken LpN.
Module Drops.
(* It is enough that 2P+13 more fits below the limit. *)
Import lin3v13_slot lin3e735_full lin3v07_zero lin3m2_ahalf lin3e17_ret lin3f27_link lin3e77_real lin3e105_skel lin3f10_guard lin3f23_read
 lin3e723_intro lin3e707_cost lin3f23_bottom lin3e714_step lin3e131_foldw lin3e136_foldv lin3e714_reserve lin3i03_meter lin3e111_marg lin3e107_cfold
 lin3f79_pot lin3xb8_zeron lin3b1_jump lin3e17_val lin3e51_blife lin3e51_wakef lin3e107_cons lin3e131_tgw lin3e735_band lin3e707_train lin3e723_word
 lin3e39_sz lin3e123_tg lin3e731_render lin3e93_sweep lin3xu3_core lin3xv7_read.
Local Opaque p4 BQ.
Theorem read_drops x mg P m0 ms p G g1 r q s : x<=1 -> 512<=P -> rOK mg -> rOK (mg+1) -> Forall (markFit P) (m0::ms) -> markFit P G -> rN G=0 ->
 P/2<=p -> p+length (m0::ms)=2*P+3 -> lin3xv7_num.roomAt P p g1 r -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+2*P+13<=limit P -> frontX x mg P q s ->
 exists o l e,StepX x s o l e /\ margin (mg+1) (p4 (Pnx P)) K1 (1-x) (q+2*P+6+x) r e /\
  forall T,den (trailRuns ((m0::ms)++[G]) (sRuns (WOv (S p))++(S0,g1)::T)) 0inf=o (den T 0inf).
Proof.
 intros X01 L R0 R1 All Hg G0 Ph Sum Gb Q Lim H.
 exact (lin3xx3_fit.read_dropsW x mg P (P/2) m0 ms p G g1 r q s X01 (lin3xx3_fit.half_floor P L) R0 R1 All Hg G0 Ph Sum Gb Q Lim H).
Qed.
End Drops.
Section Low.
Variables (P h j:nat) (x:Z).
Hypothesis Rg : RegSz P.
Hypothesis Ch : ChSz P.
Hypothesis M4 : (P mod 4=0)%nat.
Hypothesis X3 : (x mod 4=3)%Z.
Hypothesis H2 : (2<=h)%nat.
Hypothesis J : (h+j<P)%nat.
Hypothesis J2 : (j<=P/2)%nat.
Hypothesis W : windowed P h x.
Hypothesis X0 : (0<=x)%Z.
Hypothesis Cap : (x<=AP P)%Z.
Hypothesis Sl : exists e a b,lin3xt9_core.ddSlot P x e a b.
Hypothesis On : onStrip P j x.
Theorem low_facts :
 let '(ws,(q,n,T,v)):=cascade P j x in
 length ws=j /\ 1<=n<=P /\ q=P-j+(P-n) /\ Forall (lin3xv7_read.markFit P) (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v])) /\
 lin3xv7_read.markFit P (Z.to_N (shortToken q n T-2)) /\ rN (Z.to_N (shortToken q n T-2))=0 /\
 (0<=shortCost (P+(P-n)) n T<=274*(scale P*scale P))%Z /\ (shortCost (P+(P-n)) n T mod 4=0)%Z /\
 (n,T)=fst (lin3e775_law.priceSeek P (lowered P j x)) /\ lin3xu3_num.stopAt P n T.
Proof. exact (lin3xx7_read.low_facts P h j x Rg Ch M4 X3 H2 J J2 W X0 Cap Sl On). Qed.
Definition roomFor (g:N) (r:nat) : Prop := let '(_,(_,n,T,_)):=cascade P j x in lin3xv7_num.roomAt P (2*P+2) (lin3xv7_num.restRung g (P+(P-n)) n T) r.
Theorem room_two g : (446*(scale P*scale P)<=Z.of_N g)%Z -> (Z.of_N g<=64*p4 (Pnx P))%Z -> rN g=3 -> roomFor g 3.
Proof. exact (lin3xx7_read.room_two P h j x Rg Ch M4 X3 H2 J J2 W X0 Cap Sl On g). Qed.
Theorem room_zero b c : lin3e42_fast.RegA P -> lin3e722_price.earlyPrice P b -> lin3e722_price.earlyPrice P c -> (150*lin3e772_index.chargeAt P (lowered P j x)<=3999*scale P)%Z -> roomFor (lin3e271_full.train_cost P b c) 1.
Proof. exact (lin3xx7_read.room_zero P h j x Rg Ch M4 X3 H2 J J2 W X0 Cap Sl On b c). Qed.
Theorem low_read x0 mg g r y s : x0<=1 -> r<4 -> (Z.of_N g<=64*p4 (Pnx P))%Z -> roomFor g r ->
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+2*P+13<=limit P -> lin3xu3_core.frontX x0 mg P y s ->
 exists o l e,lin3xu3_core.StepX x0 s o l e /\ lin3e714_reserve.margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.K1 (1-x0) (y+2*P+6+x0) r e /\
  forall R,den (cascadeBack P j x g R) 0inf=o (den R 0inf).
Proof.
 intros X01 R4 Gu Rm R0 R1 Y Lim Fr. pose proof low_facts as Fa. pose proof (proj1 Rg) as Big. unfold roomFor in Rm.
 unfold cascadeBack. destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct Fa as (Len & N & Q & All & Tk & T0 & Cb & C4 & _).
 pose proof (lin3xv7_num.rung_rest P j n T g r ltac:(lia) ltac:(lia) N R4 Gu (proj1 Cb) Rm) as Rs. rewrite <-Q in Rs.
 unfold dropped,shortTape. assert (Lm:length (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v]))=S j) by (rewrite length_map,length_app;cbn [length];lia).
 destruct (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v])) as [|m0 ms] eqn:Em;[discriminate|].
 replace (q+n+3) with (S (2*P+2-j)) by lia.
 exact (Drops.read_drops x0 mg P m0 ms (2*P+2-j) _ _ r y s X01 ltac:(lia) R0 R1 All Tk T0 ltac:(pose proof (Nat.div_mod P 2 ltac:(lia));lia) ltac:(rewrite Lm;lia) Rs Y Lim Fr).
Qed.
End Low.
End lin3xy3_read.

Module lin3yb1_mread.
(* Reading the tape a missed contact leaves under the root row, the price x and the slot (gap G, fee a, word b) as variables.
   readAt P B f g : from the row's exit the register walks B and leaves front (f,3), at most g deeper. read_high (strips, x <= 9 X), read_fall (15 A >
   512 X), read_lean (867 X <= 100 x, x + 8 LpN f <= toll) for oddSlot; read_even for evenSlot. *)
Import Individual62 lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e525_tick lin3e659_bound
 lin3e671_law lin3e699_guard lin3e714_train lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured
 lin3e227_upper lin3xv7_num lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation sixGap := lin3e525_tick.sixGap.
Local Notation fitF := lin3xx3_fit.fitF.
Local Notation mod4_two := lin3xv9_fall.mod4_two.
Local Notation endRes := lin3exi_bottom.endRes.
Local Notation oddSlot := lin3yb1_mslot.oddSlot.
Local Notation evenSlot := lin3yb1_mslot.evenSlot.
Local Notation backB := lin3yb1_mway.backB.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3e786_switch.secondOut
 lin3e735_fee.middleFee lin3e288_reserve.save shortCost shortToken LpN lin3h15_e504_hist.due upperP.
Definition readAt (P:nat) (B:list run->list run) (f:lin3f27_link.front) (gr:nat) : Prop := forall y s,Pnx P+36<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX 1 9 P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3i42_link.stateG 10 (Pnx P) (f,3) (y+gr) e /\ forall X,den (B X) 0inf=o (den X 0inf).
Section Odd.
Variables (k f:nat) (x:Z) (a b:option N).
Local Notation P := (upperP k).
Hypothesis K : 7<=k.
Hypothesis Rg : lin3e38_sz.RegSz P.
Hypothesis Ch : lin3e39_sz.ChSz P.
Hypothesis M4 : P mod 4=0.
Hypothesis X3 : (x mod 4=3)%Z.
Hypothesis X0 : (0<=x)%Z.
Hypothesis Res : (x mod lin3e9_inv.mZ (k+5)=lin3e38_k2.c2K k)%Z.
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis Sa : oddSlot P a b.
Definition highF : lin3f27_link.front := match b with None => F1 | Some _ => FV end.
Definition highG : nat := match b with None => 2*P+7 | Some _ => 4*P+13 end.
Definition exitF : lin3f27_link.front := match b with None => FV | Some _ => F1 end.
Definition growF : nat := match b with None => 2*P+7 | Some _ => 4*P+11 end.
Lemma fam_x : lin3xu9_cast.fam lin3e774_land.good P (k+5) x.
Proof. pose proof (lin3xu2_enter.windowed_root k x ltac:(lia) Res) as W. change (lin3e38_lvl.PL k 1) with P in W. exact (lin3xu9_cast.fam_windowed P (k+5) x W). Qed.
Section Strip.
Variable i : nat.
Hypothesis Sl : exists a b G,highSlot P x a b G.
Hypothesis J : k+5+S i<P.
Hypothesis J2 : S i+f<=P.
Hypothesis On : onStrip P (S i) x.
Theorem high_facts :
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 length (sixLabel P::ws)=S i /\ 1<=n<=P /\ q=P-S i+(P-n) /\ Forall (lin3xx3_fit.fitF P f) (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v])) /\
 lin3xx3_fit.fitF P f (Z.to_N (shortToken q n T-2)) /\ rN (Z.to_N (shortToken q n T-2))=0 /\
 (0<=shortCost (P+(P-n)) n T<=274*(scale P*scale P))%Z /\ (shortCost (P+(P-n)) n T mod 4=0)%Z /\
 (n,T)=fst (lin3e775_law.priceSeek P (lowered P (S i) x)) /\ lin3xu3_num.stopAt P n T.
Proof.
 destruct Sl as (a0 & b0 & G & Sl0).
 pose proof (lin3e38_sz.KR_R P Rg) as KE. pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg.
 change (4^Z.of_nat P)%Z with (scale P) in *.
 pose proof (lin3xx3_fit.floor_le P f Fo) as Hf. rewrite (lin3xv7_root.p4_scale P) in Hf.
 assert (Pn:(p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)))%Z) by apply lin3xu3_num.pnx_big.
 assert (Sq:(1000*scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P))%Z) by (split;(first [clear - Bg LA NA X3; nia | clear - Bg LA NA; nia | clear - Bg LA X3; nia | nia])).
 assert (Lo:(p4 f+2<=6*Z.of_N (LpN (P-S i))+2)%Z).
 { pose proof (lin3e35_hcr.pow4_L (P-S i)) as E. rewrite <-lin3e93_sweep.p4_eq,lin3e105_skel.p4S' in E.
   pose proof (lin3x11_debris.p4_mono f (P-S i) ltac:(clear - J J2 K X0 X3;lia)) as M2.
   pose proof (lin3f27_link.p4_nonneg (P-S i)). pose proof (lin3e35_kap.LpN_lin (P-S i)). (clear - E H0 J K M2; lia). }
 assert (Hx:(15*(4*x)<=512*scale P)%Z).
 { pose proof (proj1 (strip_edges P (S i) x ltac:(lia)) On) as [_ E]. pose proof (scale_pos (S i)) as Y0. unfold lin3e772_index.chargeAt in E.
   destruct (Z_le_gt_dec (15*(4*x)) (512*scale P)) as [G0|G0];[exact G0|exfalso].
   assert (E2:(512*scale P*scale (S i)<=15*(12*Z.of_nat P+16+4*x)*scale (S i))%Z) by (apply Z.mul_le_mono_nonneg_r;(clear - Bg G0 X3 Y0;lia)).
   replace ((512*scale (S i)-40)*scale P)%Z with (512*scale P*scale (S i)-40*scale P)%Z in E by ring. pose proof (scale_pos P). lia. }
 pose proof (lin3xu9_visit.high_visit _ lin3xu9_res.res_good P (k+5) x a0 b0 G i (p4 f+2)%Z (64*p4 (Pnx P))%Z ltac:(clear - K;lia) J fam_x Sl0 On Lo
   ltac:(clear - Bg Hf Hx J K KE LA NA Pn Sq X0 X3;lia) ltac:(clear - Bg LA Pn Sq;lia)) as Vis.
 destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Vis as (Fl & _ & (Nl & _ & _ & All)). pose proof Fl as (Len & _ & _ & N & Q & _).
 destruct (lin3xv7_num.lowered_band P (S i) x ltac:(lia) X3 On) as (_ & LoY & _).
 assert (Y0:(0<=lowered P (S i) x)%Z) by (unfold lin3e772_index.chargeAt in LoY;(clear - Bg LoY NA;lia)).
 destruct (lin3xv7_num.rung_token P (S i) x n T _ q v Rg Ch M4 ltac:(clear - J K;lia) Y0 X3 On Fl Nl) as ((R0 & Tk) & Cb & C4).
 split;[exact Len|]. split;[exact N|]. split;[(clear - J K N Q X0 X3; lia)|]. split;[|split;[|split;[exact R0|split;[exact Cb|split;[exact C4|split;[exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Fl))))))|]]]]]].
 - rewrite Forall_map. cbn [List.app]. constructor.
   + unfold lin3xx3_fit.fitF. pose proof (lin3f27_link.p4_nonneg f). unfold sixLabel. (clear - Bg Hf LA Pn Sq; lia).
   + eapply Forall_impl;[|exact All]. intros m Hm. unfold lin3xx3_fit.fitF. cbv beta in Hm. rewrite Z2N.id by (pose proof (lin3f27_link.p4_nonneg f);(clear - H Hm J K X0 X3;lia)). lia.
 - unfold lin3xx3_fit.fitF. rewrite (lin3xv7_root.p4_scale P) in Tk. clear - Bg Hf J K Tk X0 X3;lia.
 - exact (lin3xv7_num.lowered_stop P (S i) x n T _ q v ltac:((clear - J K; lia)) ltac:((clear - J K; lia)) X3 On Fl Nl).
Qed.
Theorem high_read x0 mg g r y s : x0<=1 ->
 (let '(_,(q,n,T,_)):=cascadeH P i x in lin3xv7_num.roomAt P (2*P+2-S i) (lin3xv7_num.restRung g q n T) r) ->
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX x0 mg P y s ->
 exists o l e,lin3xu3_core.StepX x0 s o l e /\ lin3e714_reserve.margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.K1 (1-x0) (y+2*P+6+x0) r e /\
  forall R,den (highBack P i x g R) 0inf=o (den R 0inf).
Proof.
 intros X01 Rm R0 R1 Y Lim Fr. pose proof high_facts as Fa. pose proof (proj1 Rg) as Big.
 unfold highBack. destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Fa as (Len & N & Q & All & Tk & T0 & Cb & C4 & _).
 unfold dropped,shortTape. assert (Lm:length (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v]))=S (S i)) by (rewrite length_map,length_app;cbn [length] in *;(clear - J K Len X0 X3;lia)).
 destruct (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v])) as [|m0 ms] eqn:Em;[discriminate|].
 replace (q+n+3) with (S (2*P+2-S i)) by (clear - Big J K N Q X0 X3; lia).
 exact (lin3xx3_fit.read_drops x0 mg P f m0 ms (2*P+2-S i) _ _ r y s X01 Fo R0 R1 All Tk T0 ltac:((clear - Big J J2 K; lia)) ltac:(rewrite Lm;(clear - Big J K X0 X3; lia)) Rm Y Lim Fr).
Qed.
Theorem read_high : readAt P (backB (fun p=>highBack p i) P x a b) highF highG /\ 1<=highG<=4*P+13.
Proof.
 split;[|unfold highG;destruct b;(clear - J K;lia)]. intros y s Y Lim Fr. pose proof high_facts as Fa. destruct Sa as [(g & Ea & Eb & ((Fl & Fu) & Fr3) & _)|(v1 & v2 & gf & Ea & Eb & Yb & Zb & (_ & Pb & _ & Rb) & _)];unfold highF,highG;rewrite Ea,Eb.
 - assert (Rm:let '(_,(q,n,T,_)):=cascadeH P i x in lin3xv7_num.roomAt P (2*P+2-S i) (lin3xv7_num.restRung g q n T) 3).
   { destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Fa as (_ & N & Q & _ & _ & _ & Cb & C4 & _). subst q.
     exact (lin3xv7_num.rung_rest P (S i) n T g 3 ltac:(clear - J K;lia) ltac:(clear - J K;lia) N ltac:(clear;lia) Fu (proj1 Cb) (lin3xu3_num.rest_ok P g _ Rg Ch M4 Fl Fu Fr3 Cb C4)). }
   destruct (high_read 1 9 g 3 y s ltac:(clear;lia) Rm ltac:(unfold lin3f10_guard.rOK;(clear;lia)) ltac:(unfold lin3f10_guard.rOK;(clear;lia)) Y Lim Fr) as (o & l & e & Run & Mg & D).
   exists o,l,e. split;[exact Run|]. split.
   + replace (y+(2*P+7)) with (y+2*P+6+1) by lia. exact Mg.
   + intro X. exact (D _).
 - set (g:=lin3e271_full.train_cost P v1 v2) in *. pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as RA. change (lin3e38_lvl.PL k 1) with P in RA.
   assert (L:128<=P) by (pose proof (proj1 Rg);(clear - H;lia)).
   destruct (lin3xv7_num.lowered_band P (S i) x ltac:(lia) X3 On) as (Y3 & LoY & _).
   assert (Fu:(Z.of_N g<=64*p4 (Pnx P))%Z).
   { pose proof (lin3e722_place.good_fee P _ _ RA M4 Yb Zb) as (Fu & _). change (Z.to_N _) with g in Fu. pose proof (lin3f27_link.p4_nonneg (Pnx P)). clear - Fu H X0 X3 g;lia. }
   assert (Rm:let '(_,(q,n,T,_)):=cascadeH P i x in lin3xv7_num.roomAt P (2*P+2-S i) (lin3xv7_num.restRung g q n T) 1).
   { destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Fa as (_ & Nn & Qe & _ & _ & _ & Cb & _ & Sk & St). subst q.
     refine (lin3xv7_num.rung_rest P (S i) n T g 1 ltac:(clear - L;lia) ltac:(clear - J K;lia) ltac:(exact Nn) ltac:(clear;lia) _ (proj1 Cb) _);[exact Fu|]. exact (lin3xv7_three.three_room P _ _ _ n T RA Ch M4 Yb Zb Y3 ltac:(unfold lin3e772_index.chargeAt in LoY;pose proof (lin3e38_sz.n_A P Rg) as NA;change (4^Z.of_nat P)%Z with (scale P) in NA;pose proof (lin3e38_sz.A_big P Rg) as Bg;change (4^Z.of_nat P)%Z with (scale P) in Bg;(clear - Bg LoY NA Y3;lia)) LoY (lin3xv9_three.rung_low P i _ ltac:(clear - J K;lia) X3 On) Sk St). }
   destruct (high_read 1 9 g 1 y s ltac:(clear;lia) Rm ltac:(unfold lin3f10_guard.rOK;(clear;lia)) ltac:(unfold lin3f10_guard.rOK;(clear;lia)) Y Lim Fr) as (o1 & l1 & e1 & R1 & M1 & D1).
   pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm.
   destruct (lin3xu3_core.lone_word (9+1) P 0 (y+2*P+6+1) e1 gf ltac:(clear;lia) ltac:(clear;lia) L M4 Ch ltac:(clear - L Y;lia) ltac:(clear - L Lim;lia) Pb Rb M1) as (e & It & End).
   do 2 eexists. exists e. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ R1 (lin3xu3_core.itemX 1 _ _ _ It))|]. split.
   + replace (y+(4*P+13)) with (y+2*P+6+1+0+(2*P+3)+3) by lia. exact End.
   + intro X. unfold lin3yb1_mway.backB. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
Qed.
End Strip.
Lemma fee_some : exists g,a=Some g.
Proof. destruct Sa as [(g & E & _)|(v1 & v2 & gf & E & _)];eexists;exact E. Qed.
Theorem two_tape Kd n g0 gs r0 y s : Forall (fitF P f) (g0::gs) -> (forall b0,endRes b0 (g0::gs)=2) -> 1<=Kd<=2*P -> f+1<=n<=P -> length (g0::gs)+Kd+n=2*P+2 ->
 fitF P f r0 /\ rN r0=2 -> Pnx P+36<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX 1 9 P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3i42_link.stateG 10 (Pnx P) (exitF,3) (y+growF) e /\
  forall X,den (trailRuns (g0::gs) (runsA Kd (Some r0) (runsA n a (runsB P b X)))) 0inf=o (den X 0inf).
Proof.
 intros Fit Last Kb Nb Sum R0 Y Lim Fr. pose proof (proj1 Rg) as Big. pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P)%Z with (scale P) in Bg.
 pose proof (lin3xx3_fit.floor_le P f Fo) as Hf. rewrite (lin3xv7_root.p4_scale P) in Hf.
 assert (Ar:lin3xu3_core.frontX 1 9 P y s) by exact Fr.
 assert (Rk:lin3f10_guard.rOK 9 /\ lin3f10_guard.rOK (9+1)) by (unfold lin3f10_guard.rOK;lia).
 destruct Sa as [(g & Ea & Eb & ((Fl & Fu) & Fr3) & _)|(v1 & v2 & gf & Ea & Eb & _ & _ & (((Ya & Yb) & Yr) & Pb & _ & Rb) & _)];unfold exitF,growF;rewrite Ea,Eb.
 - assert (Fe:fitF P f g) by (unfold lin3xx3_fit.fitF;split;[(clear - Bg Fl Fr3 Hf X0 X3;nia)|exact Fu]).
   destruct (lin3xz3_train.two_trains 1 P f (le_n 1) Fo Kd n g0 gs r0 g 9 y s Fit Last Kb Nb Sum (proj1 R0) (proj2 R0) Fe (proj1 Rk) (proj2 Rk) ltac:(lia) Lim Ar) as (o & l & e & Run & Mg & D).
   exists o,l,e. split;[exact Run|]. split;[rewrite Fr3 in Mg;replace (y+(2*P+7)) with (y+2*P+7) by lia;exact Mg|]. intro X. exact (D _).
 - set (g:=lin3e271_full.train_cost P v1 v2) in *.
   assert (N0:(0<=p4 (Pnx P))%Z) by exact (lin3f27_link.p4_nonneg _).
   assert (Fe:fitF P f g) by (unfold lin3xx3_fit.fitF;rewrite (lin3xv7_root.p4_scale P) in Ya;lia).
   destruct (lin3xz3_train.two_trains 1 P f (le_n 1) Fo Kd n g0 gs r0 g 9 y s Fit Last Kb Nb Sum (proj1 R0) (proj2 R0) Fe (proj1 Rk) (proj2 Rk) ltac:(lia) Lim Ar) as (o & l & e & Run & Mg & D).
   change (rN g) with (lin3e105_skel.rN g) in Mg. rewrite Yr in Mg.
   pose proof (lin3f27_link.limit_mono P (2*P+1) ltac:(lia)) as L2.
   assert (WE:lin3e723_train.wideEnough P (y+2*P+7)) by (unfold lin3e723_train.wideEnough;(clear - Big L2 Lim Y;lia)).
   destruct (lin3e734_frozen.variable_B (9+1) P (y+2*P+7) e gf ltac:(lia) Ch WE Pb Mg) as (fe & Xo & F). rewrite Rb in F.
   do 2 eexists. exists fe. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run (lin3i03_meter.vobjXM_ok _ _ _ Xo))|]. split.
   + unfold lin3i42_link.stateG. cbn [fst snd]. replace (y+(4*P+11)) with (y+2*P+7+PEof P) by (unfold PEof;lia). exact F.
   + intro X. rewrite D,lin3h97_link.frozen_view. reflexivity.
Qed.
Section Fall.
Hypothesis Sl : exists a b G,highSlot P x a b G.
Hypothesis J : k+5+(P-f)<P.
Hypothesis Hi : (512*scale P<15*lin3e772_index.chargeAt P x)%Z.
Hypothesis X9 : (x<=9*scale P)%Z.
Hypothesis Deep : lin3xx3_deep.deepFall P f x.
Theorem fall_numbers : let '(ws,(q,n,T,v)):=cascadeH P (P-f-1) x in
 length (sixLabel P::ws)=P-f /\ f+1<=n<=P /\ q+n=P+f /\ Forall (fun m=>scale f+2<=m<=64*(scale P*scale P))%Z (ws++[v]) /\
 (scale f<= -T-8*Z.of_N (LpN q)-6<=64*(scale P*scale P))%Z /\ ((-T-8*Z.of_N (LpN q)-6) mod 4=2)%Z /\ fellAll q T.
Proof.
 destruct Sl as (a0 & b0 & G & Sl0). exact (lin3xx3_deep.deep_numbers P f (k+5) x a0 b0 G Fo Rg M4 ltac:(lia) J fam_x Sl0 Hi (conj X0 X9) Deep).
Qed.
Theorem read_fall : readAt P (backB (fun p=>leanBack p (P-f-1)) P x a b) exitF growF /\ 1<=growF<=4*P+13.
Proof.
 split;[|unfold growF;destruct b;lia]. pose proof fall_numbers as Nm. pose proof Fo as (_ & Fl1 & Fl2 & _). assert (Fl3:2*f<=P) by (pose proof (Nat.div_mod_eq P 2);lia). pose proof (proj1 Rg) as Big.
 intros y s Y Lim Fr. destruct fee_some as (g & Sg).
 destruct (cascadeH P (P-f-1) x) as [ws [[[q n] T] v]] eqn:Ec. destruct Nm as (Len & N & Q & All & Rb & Rm & _).
 assert (Pn:(p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)))%Z) by apply lin3xu3_num.pnx_big.
 pose proof (scale_pos P) as X1. assert (Sq:(scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P))%Z) by (split;(clear - Big Fl3 J Lim N Q X0 X1 X3 X9; nia)).
 pose proof (lin3xu9_mark.scale_mono f P ltac:(lia)) as Hf. pose proof (scale_pos f) as H1.
 assert (Hs:p4 f=scale f) by apply lin3xv7_root.p4_scale.
 assert (Ld:Forall (fitF P f) (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2)))).
 { unfold dropped. apply Forall_app. split.
   - rewrite Forall_map. cbn [app]. constructor.
     + unfold lin3xx3_fit.fitF,sixLabel. pose proof (lin3e17_law.LpN_Z P) as LP. fold (scale (S P)) in LP. rewrite scaleS in LP. (clear - Big Fl3 H1 Hf Hs LP Pn Sq X0 X1 X3 X9; lia).
     + eapply Forall_impl;[|exact All]. intros m Hm. cbv beta in Hm. unfold lin3xx3_fit.fitF. (clear - Big Fl3 H1 Hm Hs Pn Sq X0 X1 X3; lia).
   - constructor;[|constructor]. replace (Z.to_N (Z.of_nat (6*lin3k_phi.Lp q+2)-2)) with (sixGap q) by (rewrite <-lin3xe3_bottom.six_as;(clear - Big Fl3 X3;lia)). exact (lin3xx3_read.six_fit P f q Fo ltac:(clear - Big Fl3 N Q X0 X3;lia) ltac:(clear - Big Fl3 N Q;lia)). }
 assert (Le:forall b0,endRes b0 (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2)))=2).
 { intro b0. unfold dropped. rewrite lin3exi_bottom.endRes_snoc. replace (Z.to_N (Z.of_nat (6*lin3k_phi.Lp q+2)-2)) with (sixGap q) by (rewrite <-lin3xe3_bottom.six_as;(clear - Big Fl3 X3;lia)). exact (lin3e111_int.six_res q). }
 assert (Ln:length (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2)))=P-f+2) by (unfold dropped;rewrite length_app,length_map,length_app;cbn [length] in *;(clear - Big Fl3 Len;lia)).
 set (ds:=dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2))) in *. destruct ds as [|g0 gs] eqn:Ed;[cbn [length] in Ln;(clear - Big Fl3 Ln;lia)|].
 set (r0:=Z.to_N (-T-8*Z.of_N (LpN q)-6)).
 assert (Rf:fitF P f r0).
 { unfold lin3xx3_fit.fitF,r0. rewrite Hs,Pn. clear - Rb Sq H1 X1. lia. }
 assert (Rz:(0<= -T-8*Z.of_N (LpN q)-6)%Z) by (clear - Rb H1;lia).
 destruct (two_tape q n g0 gs r0 y s Ld Le ltac:((clear - Big Fl1 Fl3 N Q; lia)) ltac:((clear - N; lia)) ltac:((clear - Big Fl3 Ln Q; lia)) (conj Rf (mod4_two _ Rz Rm)) Y Lim Fr) as (o & l & e & Run & Mg & D).
 exists o,l,e. split;[exact Run|]. split;[exact Mg|]. intro X. rewrite <-(D X). rewrite Sg. unfold lin3yb1_mway.backB. unfold leanBack. rewrite Ec. fold ds. rewrite Ed. reflexivity.
Qed.
End Fall.
Section Lean.
Variable j : nat.
Hypothesis Lo : (867*scale P<=100*x)%Z.
Hypothesis Hi : (x+8*Z.of_N (LpN f)<=tollL P)%Z.
Hypothesis Kb : 1<=j<P.
Hypothesis Dk : (0<=lin3e108_end.UKg j-(lin3e108_end.UKg P-x))%Z.
Theorem read_lean : readAt P (fun R=>trailRuns [sixGap P] (lin3exi_walk.leanRear P x j a b R)) exitF growF /\ 1<=growF<=4*P+13.
Proof.
 split;[|unfold growF;destruct b;lia]. pose proof (proj1 Rg) as Big.
 intros y s Y Lim Fr. destruct (lin3xx3_fall.lead_fit P f j x Fo Rg Lo Hi Kb Dk) as (Fit & Ln & Le). pose proof (lin3xx3_fall.lead_rest P f j x Fo Rg Lo Hi Kb Dk) as R0.
 assert (E:lin3exi_bottom.leadU P j x=sixGap P::lin3e108_l1.leanGs j (P-j-1) (Z.to_N (3*(tollL P-x)+14))) by reflexivity.
 rewrite E in Fit,Ln,Le. set (gs:=lin3e108_l1.leanGs j (P-j-1) (Z.to_N (3*(tollL P-x)+14))) in *. set (r0:=Z.to_N (Z.of_N (sixGap P)-4*(tollL P-x)-12)) in *.
 assert (Hh:f+1<=P<=P) by (destruct Fo as (_ & ? & ? & _);pose proof (Nat.div_mod_eq P 2);(clear - Big H0 H1 Kb;lia)).
 assert (Sum:length (sixGap P::gs)+j+P=2*P+2) by (rewrite Ln;clear - Kb;lia).
 assert (Kc:1<=j<=2*P) by (clear - Kb;lia).
 destruct (two_tape j P (sixGap P) gs r0 y s Fit Le Kc Hh Sum R0 Y Lim Fr) as (o & l & e & Run & Mg & D).
 exists o,l,e. split;[exact Run|]. split;[exact Mg|]. intro X. rewrite <-(D X). rewrite (lin3exi_bottom.rear_shape P j x a b X),E. reflexivity.
Qed.
End Lean.
End Odd.
(* The even date *)
Section Even.
Variables (k f:nat) (x:Z) (G:N) (b:option N) (j:nat).
Local Notation P := (upperP k).
Hypothesis K : 7<=k.
Hypothesis Rg : lin3e38_sz.RegSz P.
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis Sa : evenSlot P G b.
Hypothesis Lo : (AP P<x)%Z.
Hypothesis Hi : (x+8*Z.of_N (LpN f)<=tollL P)%Z.
Hypothesis Kb : 1<=j<P.
Hypothesis Dk : (0<=lin3e108_end.UKg j-(lin3e108_end.UKg P-x))%Z.
Definition evenF : lin3f27_link.front := match b with None => FV | Some _ => F1 end.
Definition evenG : nat := lin3xx4_read.growE P b.
Theorem read_even : readAt P (fun R=>trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G j None b R)) evenF evenG /\ 1<=evenG<=4*P+13.
Proof.
 split;[|unfold evenG,lin3xx4_read.growE;destruct b;lia]. intros y s Y Lim Fr. pose proof (proj1 Rg) as Big. destruct Sa as (_ & G1 & G2 & Wd).
 pose proof (lin3e38_sz.KR_R _ Rg) as K1. pose proof (lin3e38_sz.UK_R _ Rg) as U1. pose proof (lin3e38_sz.L_A _ Rg) as L1. pose proof (lin3e38_sz.A_big _ Rg) as A1. pose proof (lin3e38_sz.AP_R _ Rg) as A2. pose proof (lin3e38_sz.n_A _ Rg) as N1.
 assert (TE':tollL P=(8*Z.of_N (LpN P)-3*Z.of_nat P-4)%Z) by exact U1.
 assert (N2:(3*tollL P-3*x<=8*4^Z.of_nat P+100*Z.of_nat P)%Z) by lia. assert (N5:(4^Z.of_nat P<=KR P)%Z) by lia.
 assert (Rk:lin3f10_guard.rOK 9 /\ lin3f10_guard.rOK (9+1)) by (unfold lin3f10_guard.rOK;lia).
 destruct (Z_le_gt_dec (867*4^Z.of_nat P) (100*x)) as [H|H].
 - destruct (lin3xx4_read.read_even P f j x Fo Rg Big N2 H Hi Kb Dk G N5 G1 G2 9 b y s (proj1 Rk) (proj2 Rk) Wd ltac:(lia) ltac:(lia) Fr) as (o & l & e & Run & Mg & D).
   exists o,l,e. split;[exact Run|]. split;[|exact D]. unfold evenF,evenG. unfold lin3xt2_read.frontE in Mg. destruct b;exact Mg.
 - destruct (lin3xt2_read.read_even P j x Big N2 ltac:(lia) Kb Dk G N5 G1 G2 9 b y s (proj1 Rk) (proj2 Rk) Wd ltac:(lia) ltac:(lia) Fr) as (o & l & e & Run & Mg & D).
   exists o,l,e. split;[exact Run|]. split;[|exact D]. unfold evenF,evenG. unfold lin3xt2_read.frontE in Mg. destruct b;exact Mg.
Qed.
End Even.
End lin3yb1_mread.

Module lin3xy3_ladder.
(* The ladder at the line's root, C = 4m+13, price x at most AP with 352 X < 15 A.
   visit_low  : the contact visit on rung j leaves cascadeBack P j;
   read_rung  : the next pass reads it, front F1, growth 2P+7 (lin3xy3_read.low_read; at C = 1 mod 4 the fee is full and there is no older word);
   foot_small : a reading with growth at most 3P+10 is a lin3ya7_step.rootFoot (no slack);
   rung_of    : x is on rung 0 or 1.   law_ladder : the root law. *)
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3d25_window lin3e9_unit lin3e221_loop lin3e223_place lin3h05_origin lin3e512_turn
 lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr lin3e525_tick lin3h15_base lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate lin3b1_jump
 lin3e35_hcr lin3e35_kap lin3e15_ucls lin3e11_inv lin3e8_arith lin3e9_inv.
Local Open Scope nat_scope.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation saved := lin3e594_prefix.saved.
Local Opaque lin3e227_relay.balanceAt.
Local Notation low n := (lin3e257_measured.lowD (level n) 3).
Local Notation seed n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation lx := lin3yb1_mnum.lx.
Local Notation oddSlot := lin3yb1_mslot.oddSlot.
Local Notation backB := lin3yb1_mway.backB.
Local Notation P n := (upperP (level n)).
Local Notation X n := (4^Z.of_nat (upperP (level n)))%Z.
(* The bottom can be read when 2P+13 more fits below the limit. *)
Local Notation firstOverL := lin3h68_root.firstOverL.
Definition readS (P:nat) (B:list run->list run) (f:lin3f27_link.front) (gr:nat) : Prop := forall y s,Pnx P+36<=y -> y+2*P+13<=lin3e714_train.limit P -> lin3xu3_core.frontX 1 9 P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3i42_link.stateG 10 (Pnx P) (f,3) (y+gr) e /\ forall X,den (B X) 0inf=o (den X 0inf).
Theorem foot_small n CR h Br f gr : h<=CR/2 -> readS (upperP (level n)) Br f gr -> 1<=gr<=3*upperP (level n)+10 -> lin3ya7_step.rootFoot n CR h Br (f,3).
Proof.
 intros Hh Rd Gr mm fr lo hi q s Um Nf G (Lo & Hi) F. unfold lin3ya7_step.footConc in *. unfold lin3x11_rowm.rowGuardM,lin3f27_link.rowGrow in *. unfold lin3ya7_exit.savedAt in F.
 cbv zeta in G. change (dP (lin3e257_measured.lowD (level n) 3)) with (upperP (level n)) in *. set (d:=lin3e257_measured.lowD (level n) 3) in *. set (r:=@lin3h15_e504_hist.due true (level n) 0) in *.
 remember (mm-CR) as t eqn:Et. destruct t as [|a];[exfalso;lia|].
 change (lin3e716_iter.savedCount d r CR (CR/2) (S a)) with (lin3e716_iter.savedCount d r CR h (S a)) in *. set (sc:=lin3e716_iter.savedCount d r CR h (S a)) in *.
 destruct G as (_ & _ & L & Ok & Gd & _ & _ & _ & L1 & H1). change (Z.to_nat (9-536870912)) with 0 in L1.
 assert (HP:upperP (level n)<=Pnx (upperP (level n))) by (unfold Pnx;clear;lia).
 set (fb:=match fr with lin3f27_link.F1=>true | _=>false end).
 assert (M0:lin3e727_six.funding 9 fb (upperP (level n)) (q+sc) 3 s) by (unfold fb,lin3h97_link.frontS in *;destruct fr;[exact F|exact F|congruence]).
 destruct (lin3v13_scan.rewind_v d r CR (Ok ltac:(lia)) 9%Z CR h (S a) ltac:(lia) (le_n _) Gd fb (q+sc) s ltac:(lia)
   ltac:(change (dP d) with (upperP (level n));fold sc;clear - H1 Hh Hi;lia) M0) as (o1 & l1 & e1 & y1 & Run1 & M1 & Sz & D1).
 change (dP d) with (upperP (level n)) in M1,Sz. fold sc in Sz.
 assert (Ar:lin3xu3_core.frontX 1 9 (upperP (level n)) y1 e1).
 { unfold lin3xu3_core.frontX. destruct ((match a with 0=>negb fb | S _=>true end) && lin3v13_scan.tightAt d r CR h)%bool;cbn [lin3v13_scan.endF] in M1;[right|left];exact M1. }
 destruct (Rd y1 e1 ltac:(clear - Sz Lo L1;lia) ltac:(clear - Sz H1 Hh Hi;lia) Ar) as (o2 & l2 & e2 & Run2 & M2 & D2).
 do 3 eexists. exists (y1+gr).
 split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[exact M2|].
 split;[clear - Sz;lia|]. split;[clear - Sz Gr Hh;lia|]. split;[clear - Sz;lia|].
 intro T. rewrite D1,D2. reflexivity.
Qed.

Section Rung.
Variables (n C j:nat).
Local Notation k := (level n).
Local Notation p := (upperP (level n)).
Local Notation x := (lx (level n) C).
Hypothesis K : 7<=k.
Hypothesis F : firstOverL true k C.
Hypothesis Odd : C mod 2=1.
Hypothesis Cap : (x<=AP p)%Z.
Hypothesis J : k+5+j<p.
Hypothesis On : lin3xu2_core.onStrip p j x.
Lemma cap_at : lin3xy3_scan.capL true k C. Proof. exact (conj Odd Cap). Qed.
Lemma ge_one : 1<=C. Proof. pose proof (Nat.div_mod_eq C 2). lia. Qed.
Theorem visit_low g b : lin3e776_enough.enoughSlot p g -> lin3yb1_mway.visitAt n C (sixGap p) (Some g) b (backB (fun q=>lin3xu2_row.cascadeBack q j) p x (Some g) b).
Proof.
 intros Fee _ R. destruct (lin3xy3_scan.short_scanL true k C K F cap_at) as (Scan & LP & RL & New).
 pose proof (lin3xu2_inst.cascade_low k 3 _ _ g (runsB p b R) j ltac:(clear - K;lia) J Scan) as W. cbv zeta in W,LP,RL,New. change (dP (low n)) with p in W,LP,RL.
 rewrite LP in W. specialize (W (lin3yb1_mnum.lx_res k C K F ge_one) On Fee). rewrite RL in W.
 rewrite (lin3h70_root.bottom_cashL true k C) in W by (clear - K;lia).
 do 4 eexists. split;[|split;[exact W|]].
 - reflexivity.
 - destruct (lin3yb1_mway.half_mark n C K Odd) as (_ & _ & _ & _ & _ & ->). split;[exact New|]. reflexivity.
Qed.
Lemma slot_low : exists e a b,lin3xt9_core.ddSlot p x e a b.
Proof.
 destruct (lin3xy3_scan.short_scanL true k C K F cap_at) as (Scan & LP & _). cbv zeta in Scan,LP. set (rs:=saved (low n) (seed n) C (markerAt 2 C)) in *. set (a:=lin3e570_row.rowIn (low n) (seed n) C) in *.
 destruct (lin3h70_root.bottom_readyL true k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V _].
 pose proof (lin3e669_align.floor_value (low n) (seed n) C 0 V ltac:(clear;lia)) as A0. rewrite (lin3xu3_back.value_zero (low n) (seed n) C (proj1 V)) in A0. fold a in A0.
 change (lin3e41_tow.dlo (low n)) with (lin3e38_fin.lo2K k) in A0. unfold lin3e38_fin.lo2K in A0.
 destruct (lin3xd0_row.cross_short (low n) a rs 0%N 0%N (Z.to_N (a+Z.of_N (lin3e9_unit.bOf (S (lin3e41_tow.dP (low n))) 0))) Scan (N.le_0_l _) ltac:(rewrite Z2N.id by (clear - A0;lia);clear - A0;lia)) as (Bs & u & b & _ & E0 & CD & _).
 change (lin3e41_tow.dP (low n)) with p in CD,LP. rewrite LP in CD.
 eexists. exists u,b. exact (conj E0 CD).
Qed.
Hypothesis J2 : j<=p/2.
Theorem read_rung a : oddSlot p a None -> readS p (backB (fun q=>lin3xu2_row.cascadeBack q j) p x a None) lin3f27_link.F1 (2*p+7).
Proof.
 intros Sa y s Y Lim Fr. destruct (lin3yb1_mnum.lx_nums k C K F ge_one) as (Rg & Ch & M4 & X3 & X0). pose proof (proj1 Rg) as Big.
 destruct Sa as [(g & -> & _ & ((Fl & Fu) & Fr3) & _)|(v1 & v2 & gf & _ & Eb & _)];[|discriminate Eb].
 pose proof (lin3xu2_enter.windowed_root k x ltac:(lia) (lin3yb1_mnum.lx_res k C K F ge_one)) as W. change (lin3e38_lvl.PL k 1) with p in W.
 pose proof (lin3xy3_read.room_two p (k+5) j x Rg Ch M4 X3 ltac:(lia) J J2 W X0 Cap slot_low On g Fl Fu Fr3) as Rm.
 destruct (lin3xy3_read.low_read p (k+5) j x Rg Ch M4 X3 ltac:(clear - K;lia) J J2 W X0 Cap slot_low On 1 9 g 3 y s ltac:(clear;lia) ltac:(clear;lia) Fu Rm ltac:(unfold lin3f10_guard.rOK;(clear;lia)) ltac:(unfold lin3f10_guard.rOK;(clear;lia)) Y Lim Fr) as (o & l & e & Run & Mg & D).
 exists o,l,e. split;[exact Run|]. split.
 - replace (y+(2*p+7)) with (y+2*p+6+1) by lia. exact Mg.
 - intro T. exact (D _).
Qed.
End Rung.
Lemma rung_room k j : 7<=k -> j<=1 -> k+5+j<upperP k /\ j<=upperP k/2.
Proof.
 intros K J. destruct (lin3e42_fast.regA_PL k 1 ltac:(lia)) as (Rg & _). pose proof (proj1 Rg) as B. change (lin3e38_lvl.PL k 1) with (upperP k) in B.
 pose proof (lin3e38_win.P2_ka k ltac:(lia)) as S0. change (Pnx (PK k)) with (upperP k) in S0. split;[lia|]. apply Nat.div_le_lower_bound;lia.
Qed.
Lemma rung_of k C : 7<=k -> firstOverL true k C -> 1<=C -> (lx k C<=AP (upperP k))%Z -> (352*4^Z.of_nat (upperP k)<15*lin3e772_index.chargeAt (upperP k) (lx k C))%Z ->
 exists j,j<=1 /\ lin3xu2_core.onStrip (upperP k) j (lx k C).
Proof.
 intros K F C1 Cap Lo. destruct (lin3yb1_mnum.lx_nums k C K F C1) as (Rg & _). set (q:=upperP k) in *. pose proof (lin3e38_sz.AP_R q Rg) as AE. pose proof (lin3e38_sz.L_A q Rg) as LA.
 pose proof (lin3e774_residue.scaleS q) as S1. pose proof (proj1 Rg) as B. assert (Sp:lin3e774_residue.scale (S (q-1))=lin3e774_residue.scale q) by (f_equal;lia).
 destruct (Z_le_gt_dec (15*lin3e772_index.chargeAt q (lx k C)) (472*4^Z.of_nat q)) as [H|H];[exists 0|exists 1];(split;[(clear;lia)|]);
 unfold lin3xu2_core.onStrip,lin3e775_seed.lowStart,lin3e772_index.chargeAt in *;cbn [lin3xu2_seed.raise];
 change (4^Z.of_nat q)%Z with (lin3e774_residue.scale q) in *;rewrite ?Sp,?S1;split;(clear - AE Cap H LA Lo Sp q;lia).
Qed.
Theorem law_ladder n m : let C:=4*m+13 in 7<=level n -> level n<=16*m+43 -> firstOverL true (level n) C -> S C<lin3h92_meter.lastTurnL (level n) -> (forall Q,Q<C -> lin3h05_origin.roomAtO true n Q) ->
 (lx (level n) C<=AP (P n))%Z -> (352*X n<15*lin3e772_index.chargeAt (P n) (lx (level n) C))%Z ->
 exists h Br,lin3ya7_step.rootLaw n m (S C) h Br (lin3f27_link.F1,3).
Proof.
 intros C K HD F Late Room Cap Lo.
 assert (Odd:C mod 2=1) by exact (lin3x08_plug.odd_one m). assert (C1:1<=C) by (unfold C;lia). assert (EC:lin3x03_mid.cutDate m 1=C) by (unfold lin3x03_mid.cutDate,C;lia).
 destruct (rung_of (level n) C K F C1 Cap Lo) as (j & J1 & On). destruct (rung_room (level n) j K J1) as (J & J2).
 destruct (lin3yb1_mslot.slot_one n m K HD (fun q H=>proj1 F q ltac:(unfold C;lia))) as (a & b & Er & Sa & ->). fold C in Er.
 destruct (lin3yb1_mway.half_mark n C K Odd) as (_ & _ & _ & _ & _ & Hm).
 exists (S C/2),(backB (fun q=>lin3xu2_row.cascadeBack q j) (P n) (lx (level n) C) a None).
 split;[exact (lin3x10_root.ready_any n C K F Late)|]. split;[lia|]. split.
 - rewrite Hm. apply (lin3ya7_roots.tags_first n C _ K);[exact (lin3yb1_mnum.mark_le C C1)|]. intros i I.
   destruct (lin3h70_root.bottom_readyL true (level n) (PeanoNat.Nat.lt_le_incl _ _ K)) as [V _]. pose proof V as (D & _ & Cp & _). pose proof (lin3yb1_mnum.mark_le C C1) as ML.
   exact (Z.le_trans _ _ _ (lin3e573_order.mark_order (low n) (seed n) C i C (markerAt 2 C) D Cp ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) Cap).
 - split.
   + destruct Sa as [(g & Ea & Eb & Ff & En)|(v1 & v2 & gf & _ & Eb & _)];[|discriminate Eb]. subst a.
     pose proof (lin3yb1_mway.way_gen n m 1 (sixGap (P n)) (Some g) None (backB (fun q=>lin3xu2_row.cascadeBack q j) (P n) (lx (level n) C) (Some g) None) K HD ltac:(lia)) as W. cbv zeta in W. rewrite EC in W.
     exact (W F Late Room Er (visit_low n C j K F Odd Cap J On g None En)).
   + apply (foot_small n (S C) (S C/2) _ lin3f27_link.F1 (2*P n+7) (le_n _) (read_rung n C j K F Odd Cap J On J2 a Sa)). lia.
Qed.
End lin3xy3_ladder.

Module lin3xy3_cover.
(* At every line level the occupied root at C = 1 mod 4 with x <= AP has a root law.
   law_one6 : for a price up to 6 X.
   law_wide_one : 16 X < A, 15 A <= 352 X : the arrival of lin3xt1_lroot, the slot of lin3xy3_slot.
   law_mid_one : 112 X < 15 A, A < 8 X + 3 P + 12 : the arrival of lin3xy3_mid (ordinary merge visit), the same slot.
   For 352 X < 15 A and x <= AP the law is lin3xy3_ladder.law_ladder. occ_one_law puts them together. *)
Import lin3r_rules lin3e41_tow lin3e221_loop lin3e223_place.
Local Notation lx := lin3yb1_mnum.lx.
Local Notation X k := (4^Z.of_nat (upperP k))%Z.
Local Notation charge k x := (lin3e772_index.chargeAt (upperP k) x).
Local Notation rootLaw := lin3ya7_step.rootLaw.
Local Opaque lin3h68_root.rootDateL lin3h92_meter.lastTurnL.
Theorem law_one6 n m : 7<=level n -> (forall Q,Q<4*m+13 -> @lin3h17_e546_gate.rootLimit true (level n) Q) -> lin3x08_ready.rootReady n (S (4*m+13)) -> lin3w09_root.rootPart n m (S (4*m+13)) (lin3x03_mid.cutRow n m 2) ->
 (lx (level n) (4*m+13)<=6*X (level n))%Z -> exists h Br f,rootLaw n m (S (4*m+13)) h Br (f,3).
Proof.
 intros K Lim Rd Rp Low. destruct (lin3xy3_slot.line_slot n m K Lim Low) as (Sl & Fr). do 3 eexists.
 refine (lin3ya7_roots.law_slot n m _ _ _ Rd Rp Sl Fr _). rewrite lin3x14_rootg.mark_s. unfold lin3yb1_mnum.lx in Low. rewrite lin3x14_rootg.mark_c in Low.
 apply (lin3ya7_roots.tags_first n _ _ K);[clear;lia|]. intros j J.
 destruct (lin3h70_root.bottom_readyL true (level n) (PeanoNat.Nat.lt_le_incl _ _ K)) as [V _]. pose proof V as (D & _ & Cap & _).
 refine (Z.le_trans _ _ _ (lin3e573_order.mark_order _ _ (4*m+13) j (4*m+13) (2*m+7) D Cap ltac:(clear - J;lia) ltac:(clear;lia) (le_n _) ltac:(clear - J;lia)) _).
 pose proof (proj1 (lin3e38_lvl.regPL (level n) 1 ltac:(clear - K;lia))) as S9. change (lin3e38_lvl.PL (level n) 1) with (upperP (level n)) in S9.
 pose proof (lin3h78_wide.ap_form (upperP (level n)) (lin3e38_lvl.regPL (level n) 1 ltac:(clear - K;lia))) as A. rewrite A.
 pose proof (lin3w09_rect.four_big (upperP (level n)) ltac:(clear - S9;lia)) as F.
 revert Low F S9. generalize (lin3e573_order.valueAt (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) (4*m+13) (2*m+7)) (X (level n)) (upperP (level n)). clear. intros. lia.
Qed.
Section One.
Variables (n m:nat).
Local Notation k := (level n).
Local Notation C := (4*m+13).
Hypothesis K : 7<=k.
Hypothesis HD : k<=16*m+43.
Hypothesis F : lin3h68_root.firstOverL true k C.
Hypothesis Late : S C<lin3h92_meter.lastTurnL k.
Hypothesis Room : forall Q,Q<C -> lin3h05_origin.roomAtO true n Q.
Lemma date2 : lin3x03_mid.cutDate m 2=S C. Proof. unfold lin3x03_mid.cutDate. lia. Qed.
Theorem law_wide_one : (8*X k+3*Z.of_nat (upperP k)+12<=charge k (lx k C))%Z -> (15*charge k (lx k C)<=352*X k)%Z -> exists h Br f,rootLaw n m (S C) h Br (f,3).
Proof.
 intros Lo Hi. destruct (lin3yb1_mnum.lx_nums k C K F ltac:(lia)) as (_ & _ & _ & _ & N0).
 assert (Ba:lin3xt1_lroot.bandAt n m).
 { split;[exact (proj1 F)|]. split;[exact (proj2 F)|]. split;[|lia]. split;[exact (lin3x08_plug.odd_one m)|]. split;[exact N0|right;split;[exact Lo|exact Hi]]. }
 pose proof (lin3xt1_lroot.band_ready_at n m K Ba) as Rd. pose proof (lin3xt1_lroot.root_band n m K HD Ba Room) as Rp. rewrite date2 in Rd,Rp.
 apply (law_one6 n m K (proj1 F) Rd Rp). unfold lin3e772_index.chargeAt in Hi. pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia)). lia.
Qed.
Theorem law_mid_one : (112*X k<15*charge k (lx k C))%Z -> (charge k (lx k C)<8*X k+3*Z.of_nat (upperP k)+12)%Z -> exists h Br f,rootLaw n m (S C) h Br (f,3).
Proof.
 intros Lo Hi. assert (Md:lin3xy3_scan.midL true k C) by (apply (lin3xy3_scan.mid_band k C K F (lin3x08_plug.odd_one m));split;assumption).
 assert (Ba:lin3xy3_mid.midAt n m) by (split;[exact (proj1 F)|split;[exact (proj2 F)|split;[exact Md|lia]]]).
 pose proof (lin3xy3_mid.mid_ready_at n m K Ba) as Rd. pose proof (lin3xy3_mid.root_middle n m K HD Ba Room) as Rp. rewrite date2 in Rd,Rp.
 apply (law_one6 n m K (proj1 F) Rd Rp). unfold lin3e772_index.chargeAt in Hi. pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia)). lia.
Qed.
End One.
Section Cover.
Variables (n z:nat).
Local Notation k := (level n).
Local Notation C := (lin3yb1_own.rootC (level n)).
Local Notation m := (lin3yb1_own.rootM (level n)).
Local Notation rootS := lin3yb1_root.rootS.
Hypothesis Kz : k=z+7.
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
(* Any price at most AP at C = 1 mod 4, unpaid. *)
Theorem occ_one_law : lin3yb1_root.ROOT_occ_one k -> exists h Br f,rootLaw n m (rootS k) h Br (f,3).
Proof.
 intros (T1 & Np & Cap & Bd). cbv zeta in Bd. assert (K7:7<=k) by lia.
 assert (Es:rootS k=S C) by (unfold lin3yb1_root.rootS;destruct (lin3yb1_root.pays_dec k) as [Py|_];[contradiction|reflexivity]). rewrite Es.
 pose proof (lin3yb1_own.own_over k K7) as Ov. pose proof (lin3yb1_own.own_depth n z Kz K9) as HD. pose proof (lin3yb1_own.own_early n z Kz K9) as Er. pose proof (lin3yb1_own.own_eq n z Kz K9) as Ec.
 assert (Room:forall Q,Q<C -> lin3h05_origin.roomAtO true n Q) by (intros Q H;exact (lin3yb1_own.own_room n z Kz K9 K41 Q (Nat.lt_le_incl _ _ H))).
 change (lin3yb1_root.rootX k) with (lx k C) in Cap,Bd. assert (E1:C=4*m+13) by lia. rewrite E1 in *.
 assert (Late:S (4*m+13)<lin3h92_meter.lastTurnL k) by lia.
 destruct Bd as [(Lo & Hi)|Lo];[exact (law_mid_one n m K7 HD Ov Late Room Lo Hi)|].
 destruct (Z_le_gt_dec (15*charge k (lx k (4*m+13))) (352*X k)) as [W|W].
 - apply (law_wide_one n m K7 HD Ov Late Room);[|exact W]. pose proof (proj1 (lin3yb1_mnum.lx_nums k (4*m+13) K7 Ov ltac:(clear;lia))) as Rg. pose proof (lin3e38_sz.n_A _ Rg) as NA. pose proof (lin3e38_sz.A_big _ Rg) as Bg. lia.
 - destruct (lin3xy3_ladder.law_ladder n m K7 HD Ov Late Room Cap ltac:(lia)) as (h & Br & RL). exists h,Br,lin3f27_link.F1. exact RL.
Qed.
End Cover.
End lin3xy3_cover.

Module lin3yb1_edge2.
(* The slot behind the line's root C = 4m+15 up to 15 A <= 352 X.  It holds one gap, the root's token (lin3xf3_root.thirdRow).
   edge_slot : the gap is 3 mod 4 and X <= gap <= 64 * 4^(Pnx P) (lin3xv7_slot.edge_token).   edge_read : the pass reads it, front FE, growth 1 (lin3xv7_slot.read_gap). *)
Import Znumtheory Zpow_facts lin3e35_kap lin3e9_unit lin3f10_guard lin3e221_loop lin3e93_sweep lin3e223_place lin3e512_turn lin3h15_e504_hist
 lin3e41_tow lin3e20_zone lin3e34_tr lin3e41_fin lin3e288_reserve lin3e42_fast lin3e525_tick lin3h15_e505_pay lin3h17_e512_turn lin3h17_e546_gate
 lin3h36_four lin3h51_adm lin3h40_route.
Local Open Scope nat_scope.
Local Notation up9 := (lin3e514_deficit.upstairs (level 5)).
Local Notation P4 := (Pnx up9).
Local Opaque lin3e227_relay.balanceAt lin3e35_kap.P0K.
Local Transparent lin3e675_zero.fitsRow.
Definition edgeGap (n m:nat) : N := @lin3h17_e512_turn.refund true (level n) (2*m+4+2).
Theorem edge_slot n m : 7<=level n -> (forall Q,Q<2*(2*m+4+2)+3 -> @lin3h17_e546_gate.rootLimit true (level n) Q) ->
 (0<=@lin3h15_e505_pay.exitPay true (level n) (2*(2*m+4+2)+3) (S (S (2*m+4+2))))%Z ->
 (15*(12*Z.of_nat (upperP (level n))+16+4*@lin3h15_e505_pay.exitPay true (level n) (2*(2*m+4+2)+3) (S (S (2*m+4+2))))<=352*4^Z.of_nat (upperP (level n)))%Z ->
 lin3e105_skel.rN (edgeGap n m)=3 /\ (lin3e93_sweep.p4 (upperP (level n))<=Z.of_N (edgeGap n m)<=64*lin3e93_sweep.p4 (Pnx (upperP (level n))))%Z.
Proof.
 intros K Lim X0 W. set (ka:=level n) in *. set (up:=upperP ka) in *. set (D:=2*m+4+2) in *. set (xC:=@lin3h15_e505_pay.exitPay true ka (2*D+3) (S (S D))) in *.
 assert (R:lin3e42_fast.RegA up) by exact (lin3e42_fast.regA_PL ka 1 ltac:(clear - K;lia)).
 assert (P4:up mod 4=0) by (apply Nat.mod_divide;[discriminate|];exists (PK ka+2);unfold up,upperP,Pnx;clear;lia).
 assert (M1:lin3e259_index.markerAt 2 (2*D+1)=S D) by (unfold lin3e259_index.markerAt;symmetry;apply (Nat.div_unique _ 2 _ 0);clear;lia).
 assert (M2:lin3e259_index.markerAt 2 (2*D+2)=S D) by (unfold lin3e259_index.markerAt;symmetry;apply (Nat.div_unique _ 2 _ 1);clear;lia).
 pose proof (lin3h99_price.early_gen ka (2*D+1) K ltac:(clear;lia) (Lim (2*D+1) ltac:(clear;lia))) as B1. rewrite M1 in B1.
 pose proof (lin3h99_price.early_gen ka (2*D+2) K ltac:(clear;lia) (Lim (2*D+2) ltac:(clear;lia))) as B2. rewrite M2 in B2.
 assert (Dg:(xC mod 4=3)%Z).
 { assert (Px:_=xC) by exact (lin3xf3_root.third_price n m K). rewrite <-Px. apply (lin3e725_tag.plain_digit _ _ _ _ (lin3xf3_guard.pl0 n K)). clear. lia. }
 pose proof (lin3xv7_slot.edge_token up _ _ xC R P4 B1 B2 X0 Dg W) as Tk. cbv zeta in Tk. destruct Tk as (Bd & V3).
 assert (E:edgeGap n m=Z.to_N (lin3e257_div.token up xC (@lin3h16_e507_seq.fee true ka D)-2)).
 { unfold edgeGap. change (@lin3h17_e512_turn.refund true (level n) (2*m+4+2)) with (Z.to_N (lin3e257_div.token up xC (@lin3h16_e507_seq.fee true ka D))-2)%N. generalize (lin3e257_div.token up xC (@lin3h16_e507_seq.fee true ka D)). clear. intro t. symmetry. apply (Z2N.inj_sub t 2). discriminate. }
 assert (Bd':(lin3e93_sweep.p4 up<=lin3e257_div.token up xC (@lin3h16_e507_seq.fee true ka D)-2<=64*lin3e93_sweep.p4 (Pnx up))%Z) by exact Bd.
 assert (V3':((lin3e257_div.token up xC (@lin3h16_e507_seq.fee true ka D)-2) mod 4=3)%Z) by exact V3. clear Bd V3.
 pose proof (lin3f27_link.p4_nonneg up) as N0. rewrite E. split;[|rewrite Z2N.id by lia;exact Bd'].
 apply (lin3xu3_num.rN_of _ 3 ltac:(lia)). rewrite Z2N.id by lia. exact V3'.
Qed.
Theorem edge_read P G : 512<=P -> lin3e105_skel.rN G=3 -> (lin3e93_sweep.p4 P<=Z.of_N G<=64*lin3e93_sweep.p4 (Pnx P))%Z -> lin3yb1_mread.readAt P (fun X=>lin3e20_zone.trailRuns [G] X) lin3f27_link.FE 1.
Proof. intros L G3 Gb y s Y Lim H. exact (lin3xv7_slot.read_gap P G y s L G3 Gb Y Lim H). Qed.
End lin3yb1_edge2.

Module lin3yb1_mlaw.
(* A root law with a larger bottom. At t = 3 the bottom of the root row left by a missed contact lifts the register by up to 4 P + 13; the size
   lin3ya7_step gives a root row (rowGrow) has 3 P + 10 there.
   rootLawX : lin3ya7_step.rootLaw with the foot allowed slack = P + 3 more. foot_read : any reading lin3yb1_mread.readAt is such a foot. The rows are
   asked for five visits later, which pays the slack (grow_later). *)
Import lin3r_rules lin3b2_rle lin3e35_kap Znumtheory Zpow_facts lin3e41_tow lin3e20_zone lin3e221_loop lin3e223_place lin3ya7_exit.
Local Open Scope nat_scope.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation rearAfter := lin3e716_iter.rearAfter.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation FV := lin3f27_link.FV.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
Import lin3ya7_step.
Definition slack (n:nat) : nat := upperP (level n)+3.
Definition footConcX n CR h (Br:list run->list run) (f:lin3i42_link.gfront) mm q s : Prop :=
 exists obj len e q',lin3i03_meter.StepM s obj len e /\ lin3i42_link.stateG 10 (Pnx (upn n)) f q' e /\
  q<=q'+1 /\ q'<=q+rowGrow (d0 n) (r0 n) CR mm+slack n /\ q+(mm-CR)*(upn n+3)<=q'+1 /\
  forall T,den (rearAfter (d0 n) (r0 n) CR h (mm-CR) (Br T)) 0inf=obj (den T 0inf).
Definition rootFootX (n CR h:nat) (Br:list run->list run) (f:lin3i42_link.gfront) : Prop := forall mm fr lo hi q s,
 CR<mm -> fr<>FV -> lin3x11_rowm.rowGuardM 9 (d0 n) (r0 n) CR h mm (fr,3) lo hi -> lo<=q -> q+slack n<=hi ->
 lin3h97_link.frontS 9 (upn n) fr (q+savedAt n CR h mm) s -> footConcX n CR h Br f mm q s.
Definition rootLawX (n m CR h:nat) (Br:list run->list run) (f:lin3i42_link.gfront) : Prop :=
 readyAt n CR h /\ h<=CR/2+1 /\ lin3e725_tag.pricesFit (d0 n) (r0 n) CR h /\
 (forall FbN ws X c,lin3w09_root.callEnd n m FbN ws X c -> exists c1,c -[tm]->* c1 /\ refusedAt n CR h (Br (rowsRuns ws X)) FbN c1) /\
 rootFootX n CR h Br f.
Theorem foot_read n CR h Br f gr : h<=CR/2 -> lin3yb1_mread.readAt (upn n) Br f gr -> 1<=gr<=4*upn n+13 -> rootFootX n CR h Br (f,3).
Proof.
 intros Hh Rd Gr mm fr lo hi q s Um Nf G Lo Hi F. unfold footConcX,slack in *. unfold lin3x11_rowm.rowGuardM,lin3f27_link.rowGrow in *. unfold savedAt in F.
 cbv zeta in G. change (dP (d0 n)) with (upn n) in *. set (d:=d0 n) in *. set (r:=r0 n) in *.
 remember (mm-CR) as t eqn:Et. destruct t as [|a];[exfalso;lia|].
 change (savedCount d r CR (CR/2) (S a)) with (savedCount d r CR h (S a)) in *. set (sc:=savedCount d r CR h (S a)) in *.
 destruct G as (_ & _ & L & Ok & Gd & _ & _ & _ & L1 & H1). change (Z.to_nat (9-536870912)) with 0 in L1.
 assert (HP:upn n<=Pnx (upn n)) by (unfold Pnx;clear;lia).
 set (fb:=match fr with lin3f27_link.F1=>true | _=>false end).
 assert (M0:lin3e727_six.funding 9 fb (upn n) (q+sc) 3 s) by (unfold fb,lin3h97_link.frontS in *;destruct fr;[exact F|exact F|congruence]).
 destruct (lin3v13_scan.rewind_v d r CR (Ok ltac:(lia)) 9%Z CR h (S a) ltac:(lia) (le_n _) Gd fb (q+sc) s ltac:(lia)
   ltac:(change (dP d) with (upn n);fold sc;clear - H1 Hh Hi;lia) M0) as (o1 & l1 & e1 & y1 & Run1 & M1 & Sz & D1).
 change (dP d) with (upn n) in M1,Sz. fold sc in Sz.
 assert (Ar:lin3xu3_core.frontX 1 9 (upn n) y1 e1).
 { unfold lin3xu3_core.frontX. destruct ((match a with 0=>negb fb | S _=>true end) && lin3v13_scan.tightAt d r CR h)%bool;cbn [lin3v13_scan.endF] in M1;[right|left];exact M1. }
 destruct (Rd y1 e1 ltac:(clear - Sz Lo L1;lia) ltac:(clear - Sz H1 Hh Hi;lia) Ar) as (o2 & l2 & e2 & Run2 & M2 & D2).
 do 3 eexists. exists (y1+gr).
 split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[exact M2|].
 split;[clear - Sz;lia|]. split;[clear - Sz Gr Hh;lia|]. split;[clear - Sz;lia|].
 intro T. rewrite D1,D2. reflexivity.
Qed.
(* five visits later the root row has grown by more than one bottom *)
Import lin3ya0_free.
Lemma grow_later n CR h L : readyAt n CR h -> CR<=L -> S L<=2*upn n -> rowGrow (d0 n) (r0 n) CR (S L)+(3*upn n+10)<=rowGrow (d0 n) (r0 n) CR (S (5+L)).
Proof.
 intros RR Late Q2. pose proof (lin3ya7_rest.saved_le n CR h (S L-CR) RR) as A. unfold lin3f27_link.rowGrow. change (dP (d0 n)) with (upn n).
 change (savedCount (d0 n) (r0 n) CR (CR/2) (S L-CR)) with (savedCount (d0 n) (r0 n) CR (CR/2) (S L-CR)).
 replace (S (5+L)-CR) with (5+(S L-CR)) by lia. rewrite (Nat.mul_add_distr_r 5 (S L-CR)).
 assert (E:savedCount (d0 n) (r0 n) CR (CR/2) (S L-CR)=savedCount (d0 n) (r0 n) CR h (S L-CR)) by (replace (S L-CR) with (S (L-CR)) by lia;reflexivity). rewrite E.
 generalize dependent (savedCount (d0 n) (r0 n) CR h (S L-CR)). intros. lia.
Qed.
End lin3yb1_mlaw.

Module lin3yb1_mroot.
(* A root row that misses at the level's own date C has a law, whatever C mod 4.  k = level N = 1 mod 4, k >= 9, x = rootX k, AP < x < toll, X = 4^P.
   miss_odd  : ROOT_miss_odd k  -> rootLawX N m (C+1) ((C+1)/2) Br (f,3). The cases are the strips up to P - ff k, the fall and the lean fall; the thin sets between them are empty by the 2-adic congruence of lin3yb1_mnum, the last one (a single point) too.
   miss_even : ROOT_miss_even k -> the same (the lean visit from an even slot, every x). *)
Import lin3r_rules lin3b2_rle lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place.
Local Notation rootC := lin3yb1_own.rootC.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation rootT := lin3yb1_own.rootT.
Local Notation AP := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation scale := lin3e774_residue.scale.
Local Notation charge := lin3e772_index.chargeAt.
Local Notation LpN := lin3b1_jump.LpN.
Local Notation ff := lin3xx3_cover.ff.
Local Notation lx := lin3yb1_mnum.lx.
Local Notation d0 k := (lin3e257_measured.lowD k 3).
Local Notation r0 k := (@lin3h15_e504_hist.due true k 0).
(* the window of lin3xx3_num.window_split holds a single point *)
Local Opaque lin3h68_root.rootDateL lastTurnL lin3e573_order.valueAt lin3e227_upper.tollL lin3e9_unit.AP upperP.
Lemma window_gone (V:Z) (P f s:nat) (D u N:Z) : (0<=V)%Z -> (0<=u)%Z -> (u<=scale f)%Z -> (2^24*scale f<=2^V)%Z -> N=(3*D+38400*u+7860)%Z -> (2^V | N)%Z -> (2^V<=Z.abs N)%Z ->
 (8*scale (P-2*s)-160*scale f<D<8*scale (P-2*s)+160*scale f)%Z -> ((2^V<=8*scale (P-2*s))%Z -> D=(8*scale (P-2*s)-12800*u-2620)%Z -> False) -> False.
Proof.
 intros V0 U0 Uf Rm En Dv Far W Ex. pose proof (lin3e774_residue.scale_pos f) as F0.
 assert (Ys:(8*scale (P-2*s)=2^(2*Z.of_nat (P-2*s)+3))%Z) by (unfold lin3e774_residue.scale;rewrite lin3xx0_root.pow4_two by (clear - Dv;lia);rewrite Z.pow_add_r by (clear - Dv;lia);change (2^3)%Z with 8%Z;ring).
 rewrite Ys in W,Ex. change (2^24)%Z with 16777216%Z in Rm.
 destruct (lin3xx3_num.above_exact V (2*Z.of_nat (P-2*s)+3) D u (scale f) N V0 ltac:(lia) U0 ltac:(lia) En Dv Far W ltac:(lia)) as (Vs & De).
 apply Ex;[apply Z.pow_le_mono_r;lia|exact De].
Qed.
Section Miss.
Variables (n z:nat).
Local Notation k := (level n).
Local Notation C := (rootC (level n)).
Local Notation m := (rootM (level n)).
Local Notation t := (rootT (level n)).
Local Notation P := (upperP (level n)).
Local Notation x := (lx (level n) (rootC (level n))).
Local Notation X := (scale P).
Hypothesis Kz : k=z+7.
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Definition lawful : Prop := exists Br f,lin3yb1_mlaw.rootLawX n m (S C) (S C/2) Br (f,3).
Lemma k7 : 7<=k. Proof. lia. Qed.
Lemma over : lin3h68_root.firstOverL true k C. Proof. exact (lin3yb1_own.own_over k k7). Qed.
Lemma big : 2*(8*k+64)<=C. Proof. exact (lin3yb1_own.own_big n z Kz K9). Qed.
Lemma c1 : 1<=C. Proof. pose proof big. lia. Qed.
Lemma cz : C=4*m+12+t /\ t<=3. Proof. exact (conj (lin3yb1_own.own_eq n z Kz K9) (proj2 (lin3yb1_own.own_date n z Kz K9))). Qed.
Lemma room_a : (16*Z.of_nat (C/2)+18<=lin3e83_law.pK k)%Z.
Proof.
 pose proof (lin3yb1_own.own_band n z Kz K9) as (_ & B2 & _ & _ & B5 & B6). change (lin3e83_law.pK k) with (Z.of_nat (P0K k)). pose proof (Nat.Div0.mul_div_le C 2) as H.
 revert B2 B5 B6 H. generalize (C/2) (P0K k) (4^(5+z)) C. clear. intros. lia.
Qed.
Lemma floor : lin3xx3_fit.floorOK P (ff k).
Proof. destruct (lin3yb1_mnum.lx_nums k C k7 over c1) as (Rg & _). exact (lin3xx3_cover.floor_ok k (PeanoNat.Nat.lt_le_incl _ _ k7) (proj1 Rg)). Qed.
Lemma room_f : (2^24*scale (ff k)<=2^(16*Z.of_nat (C/2)) /\ 4^Z.of_nat k<=scale (ff k))%Z.
Proof.
 pose proof big as BC. pose proof (Nat.div_mod_eq C 2) as E. pose proof (Nat.mod_upper_bound C 2 ltac:(lia)) as M. unfold lin3e774_residue.scale. rewrite lin3xx0_root.pow4_two by lia. split.
 - rewrite <-Z.pow_add_r by lia. apply Z.pow_le_mono_r;unfold lin3xx3_cover.ff;lia.
 - rewrite lin3xx0_root.pow4_two by lia. apply Z.pow_le_mono_r;unfold lin3xx3_cover.ff;lia.
Qed.
Lemma mark_half : S C/2<=C. Proof. pose proof c1. pose proof (Nat.Div0.mul_div_le (S C) 2). lia. Qed.
Lemma dates : lin3x03_mid.cutDate m t=C. Proof. symmetry. exact (proj1 (lin3yb1_own.own_date n z Kz K9)). Qed.
(* The law from a visit and a reading *)
Theorem law_from G a b Br f gr : lin3x03_mid.cutRow n m t=(markerAt 2 C,G,a,b) -> lin3yb1_mway.visitAt n C G a b Br -> lin3yb1_mread.readAt P Br f gr -> 1<=gr<=4*P+13 ->
 (forall j,j<S C/2 -> (lin3e573_order.valueAt (d0 k) (r0 k) C j<=AP P)%Z) -> lawful.
Proof.
 intros Er Vi Rd Gr Pr. pose proof (lin3yb1_own.own_early n z Kz K9) as Er2. assert (Late:S C<lastTurnL k) by lia. exists Br,f.
 split;[exact (lin3x10_root.ready_any n C k7 over Late)|]. split;[lia|].
 split;[exact (lin3ya7_roots.tags_first n C (S C/2) k7 mark_half Pr)|].
 split;[|exact (lin3yb1_mlaw.foot_read n (S C) (S C/2) Br f gr (le_n _) Rd Gr)].
 pose proof (lin3yb1_mway.way_gen n m t G a b Br k7 (lin3yb1_own.own_depth n z Kz K9) (proj2 cz)) as W. cbv zeta in W. rewrite dates in W.
 exact (W over Late (fun q H=>lin3yb1_own.own_room n z Kz K9 K41 q (Nat.lt_le_incl _ _ H)) Er Vi).
Qed.
Lemma lim q : q<C -> @lin3h17_e546_gate.rootLimit true k q. Proof. exact (proj1 over q). Qed.
(* The odd date *)
Section Odd.
Hypothesis Odd : C mod 2=1.
Hypothesis Pr : (AP P<x<tollL P)%Z.
Lemma odd_row : exists g b,lin3x03_mid.cutRow n m t=(markerAt 2 C,lin3e525_tick.sixGap P,Some g,b) /\ lin3yb1_mslot.oddSlot P (Some g) b /\ lin3e776_enough.enoughSlot P g.
Proof.
 destruct cz as (E & T). pose proof (Nat.div_mod_eq C 2) as D.
 assert (H:exists a b,lin3x03_mid.cutRow n m t=(markerAt 2 C,lin3e525_tick.sixGap P,a,b) /\ lin3yb1_mslot.oddSlot P a b).
 { assert (T13:t=1 \/ t=3) by lia. destruct T13 as [T1|T3];rewrite E.
   - rewrite T1. replace (4*m+12+1) with (4*m+13) by lia. destruct (lin3yb1_mslot.slot_one n m k7 (lin3yb1_own.own_depth n z Kz K9) (fun q H=>lim q ltac:(lia))) as (a & b & R & S & _). exists a,b. split;assumption.
   - rewrite T3. replace (4*m+12+3) with (4*m+15) by lia. destruct (lin3yb1_mslot.slot_three n m k7 (fun q H=>lim q ltac:(lia))) as (a & b & R & S & _). exists a,b. split;assumption. }
 destruct H as (a & b & R & Sl). pose proof Sl as Sl'. destruct Sl' as [(g & Ea & _ & _ & En)|(v1 & v2 & gf & Ea & _ & _ & _ & _ & En)];rewrite Ea in R,Sl;eexists;exists b;exact (conj R (conj Sl En)).
Qed.
Lemma odd_prices : forall j,j<S C/2 -> (lin3e573_order.valueAt (d0 k) (r0 k) C j<=AP P)%Z.
Proof.
 intros j J. pose proof (lin3x10_mergeroot.half_odd C Odd) as E. exact (proj2 (lin3x10_mergeroot.early_bounds n C k7 over Odd Pr j ltac:(rewrite <-E;exact J))).
Qed.
Theorem odd_law : lawful.
Proof.
 pose proof k7 as K. destruct (lin3yb1_mnum.lx_nums k C K over c1) as (Rg & Ch & M4 & X3 & X0). pose proof (lin3yb1_mnum.lx_res k C K over c1) as Res.
 pose proof floor as Fo. destruct room_f as (Rm & Uf). pose proof room_a as Ra. set (f:=ff k) in *. assert (Hf:k+5<f) by (unfold f,lin3xx3_cover.ff;(clear - K9;lia)).
 assert (H2f:2*f<=P) by (destruct Fo as (_ & _ & F2 & _);pose proof (Nat.div_mod_eq P 2);(clear - F2 H X0 X3 f;lia)).
 pose proof (lin3e774_residue.scale_pos f) as F0. destruct odd_row as (g & b & Er & Sa & En).
 destruct (Z_le_gt_dec x (9*X)) as [H9|H9].
 - pose proof (lin3yb1_mway.past_slot k C K over c1 Pr H9) as Ps. pose proof (lin3yb1_mway.slot_past n C K over Odd Pr Ps) as Sl.
   destruct (Z_le_gt_dec (15*charge P x) (512*X)) as [H|H].
   + destruct (Z_le_gt_dec (15*charge P x*scale (P-f)) (512*X*scale (P-f)-40*X)) as [Hs|Hs].
     2:{ exfalso. pose proof (lin3yb1_mnum.lx_near k C K c1 Ra (40*scale f) ltac:((clear - F0 Uf X3 f; lia)) ltac:((clear - F0 Rm Uf X3 f; lia))) as Nr.
         assert (Sc:(X=scale f*scale (P-f))%Z) by (rewrite <-lin3e774_residue.scale_add;f_equal;(clear - F0 H H2f Hf K9 Nr X3 f; lia)). pose proof (lin3e774_residue.scale_pos (P-f)) as Q.
         rewrite Sc in Hs,H,Nr. set (c:=charge P x) in *. set (F:=scale f) in *. set (y:=scale (P-f)) in *.
         assert (L:((512*(F*y)-15*c)*y<(40*F)*y)%Z) by (clear - F Hs c y;nia). apply Z.mul_lt_mono_pos_r in L;[|exact Q]. (clear - F F0 H L Nr Q c f y; lia). }
     assert (E:S (S (P-f-1))=S (P-f)) by (clear - H2f Hf K9 X0 X3 f; lia).
     assert (Hx:exists i,i<=P-f-1 /\ lin3xu2_core.onStrip P (S i) x).
     { apply lin3xv9_cover.strip_find.
       - pose proof (lin3xu2_seed.raise_closed 1 P ltac:(lia)) as R1. replace (S P-1) with P in R1 by (clear - E H2f Hf K9 f; lia). rewrite lin3e774_residue.scaleS in R1.
         pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P)%Z with (scale P) in *.
         unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt. (clear - AE Bg E H2f LA NA Pr R1 X3 f; lia).
       - rewrite E. pose proof (lin3xu2_seed.raise_closed (S (P-f)) P ltac:(clear - H2f Hf K9 f;lia)) as R1. rewrite lin3e774_residue.scaleS in R1. replace (S P-S (P-f)) with (P-(P-f)) in R1 by (clear - E f; lia).
         assert (Sc:(scale (P-(P-f))*scale (P-f)=scale P)%Z) by (rewrite <-lin3e774_residue.scale_add;f_equal;(clear - E Hf K9 f; lia)). pose proof (lin3e774_residue.scale_pos (P-f)) as Q.
         apply (Z.mul_le_mono_pos_r _ _ (scale (P-f)) Q).
         assert (R2:(15*lin3xu2_seed.raise P (S (P-f))*scale (P-f)=160*(scale P*scale (P-f))-40*scale P)%Z).
         { replace (15*lin3xu2_seed.raise P (S (P-f)))%Z with (5*(3*lin3xu2_seed.raise P (S (P-f))))%Z by ring. rewrite R1. replace (5*(8*(4*scale P-scale (P-(P-f))))*scale (P-f))%Z with (160*(scale P*scale (P-f))-40*(scale (P-(P-f))*scale (P-f)))%Z by ring. rewrite Sc. reflexivity. }
         unfold lin3e775_seed.lowStart. clear - E H2f Hf Hs K9 R2 Sc f;lia. }
     destruct Hx as (i & I & On). assert (J1:k+5+S i<P) by (clear - E H2f Hf I K9 X3 f;lia). assert (J2:S i+f<=P) by (clear - E H2f I J1 K9 X3 f;lia).
     destruct (lin3yb1_mread.read_high k f x (Some g) b K Rg Ch M4 X3 X0 Res Fo Sa i Sl J1 J2 On) as (Rd & Gr).
     exact (law_from _ _ _ _ _ _ Er (lin3yb1_mway.visit_high n C K over Odd Pr i g b J1 Ps On En) Rd Gr odd_prices).
   + assert (J:k+5+(P-f)<P) by (clear - H2f Hf K9 X0 X3 f;lia). assert (J1:k+5+S (P-f-1)<P) by (clear - H2f Hf K9 X0 X3 f;lia).
     assert (Dc:lin3xx3_deep.deepFall P f x \/ ~lin3xx3_deep.deepFall P f x).
     { unfold lin3xx3_deep.deepFall. destruct (lin3xu2_core.cascadeH P (P-f-1) x) as [ws [[[q n0] T] v]]. destruct (Z_le_dec (T+8*Z.of_N (LpN q)+6+scale f) 0) as [Y|Y];[left|right];exact Y. }
     destruct Dc as [Dy|Dn].
     * destruct (lin3yb1_mread.read_fall k f x (Some g) b K Rg Ch M4 X3 X0 Res Fo Sa Sl J (Z.gt_lt _ _ H) H9 Dy) as (Rd & Gr).
       pose proof (lin3yb1_mread.fall_numbers k f x K Rg M4 X0 Res Fo Sl J (Z.gt_lt _ _ H) H9 Dy) as Nm.
       refine (law_from _ _ _ _ _ _ Er (lin3yb1_mway.visit_fall n C K over Odd Pr (P-f-1) g b J1 Ps (Z.gt_lt _ _ H) _) Rd Gr odd_prices).
       destruct (lin3xu2_core.cascadeH P (P-f-1) x) as [ws [[[q n0] T] v]]. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Nm)))))).
     * exfalso. destruct Sl as (a1 & b1 & G1 & Sl). pose proof (lin3yb1_mread.fam_x k x K M4 Res) as Fam.
       destruct (lin3xx3_deep.deep_window P f (k+5) x a1 b1 G1 Fo Rg M4 ltac:(lia) J Fam Sl (Z.gt_lt _ _ H) (conj X0 H9) Dn) as (s & Tl & Win).
       pose proof (lin3yb1_mnum.lx_far k C K c1 Ra) as Far. pose proof (lin3yb1_mnum.lx_two k C K c1 Ra) as Two. pose proof (lin3yb1_mnum.room_two k C K c1 Ra) as TR.
       pose proof (lin3xx0_contact.upper_u k ltac:(clear - K Two;lia)) as Pu. set (Vv:=(16*Z.of_nat (C/2))%Z) in *.
       pose proof (lin3xx3_num.below_div Vv (Z.of_nat k) (Z.of_nat P) x ltac:(clear - TR Two Vv;lia) ltac:(clear - Two Vv;lia) Pu Two) as Dv.
       pose proof (lin3yb1_mnum.lx_exact k C K c1 Ra s) as Ex. fold Vv in Ex.
       unfold lin3e772_index.chargeAt in Far,Win,Ex. change (4^Z.of_nat P)%Z with (scale P) in Dv.
       set (D:=(15*(12*Z.of_nat P+16+4*x)-512*scale P)%Z) in *.
       assert (D0:(0<D)%Z) by (unfold lin3e772_index.chargeAt in H;unfold D;(clear - D Dv H Two Vv;lia)).
       destruct (lin3xx3_num.window_split P f s D Tl Win) as [(T2 & Lo & Hi)|(T2 & Sm)];[|(clear - D D0 Dv F0 Far H2f H9 Hf J1 K9 Pu Rm Sm TR Two Uf Vv X0 X3 f; lia)].
       refine (window_gone Vv P f s D (4^Z.of_nat k) _ _ _ Uf Rm eq_refl Dv Far (conj Lo Hi) _);[exact (proj1 TR)|clear - K;lia|].
       intros Vs De. apply (Ex T2 Vs). unfold D in De. clear - De. lia.
 - assert (H:(x+8*Z.of_N (LpN f)<=tollL P)%Z).
   { pose proof (lin3e17_law.LpN_Z f) as Lf. fold (scale (S f)) in Lf. rewrite lin3e774_residue.scaleS in Lf.
     pose proof (lin3yb1_mnum.lx_toll k C K over c1 Ra (8*Z.of_N (LpN f)) ltac:(clear - Lf Uf X0 X3 f;lia) ltac:(clear - Lf Rm Uf X0 X3 f;lia) (proj2 Pr)) as Nt. lia. }
   pose proof (lin3yb1_mway.drop_any n C K over Odd Pr) as (Kb & Dk & _). change (dP (d0 k)) with P in Kb,Dk.
   assert (Lo:(867*X<=100*x)%Z) by (clear - H9 X0 X3;lia).
   destruct (lin3yb1_mread.read_lean k f x (Some g) b K Rg Ch M4 X3 X0 Fo Sa _ Lo H Kb Dk) as (Rd & Gr).
   assert (Ov:(lin3xe3_num.overrun P x<=0)%Z).
   { unfold lin3xe3_num.overrun. rewrite lin3xe3_num.six_val. pose proof (lin3e38_sz.UK_R P Rg) as TE. assert (TE':tollL P=(8*Z.of_N (LpN P)-3*Z.of_nat P-4)%Z) by exact TE.
     pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P)%Z with (scale P) in *. clear - Bg Gr H9 LA TE' X3;lia. }
   exact (law_from _ _ _ _ _ _ Er (lin3yb1_mway.visit_lean n C K over Odd Pr (Some g) b Ov) Rd Gr odd_prices).
Qed.
End Odd.
(* The even date *)
Section Even.
Hypothesis Ev : C mod 2=0.
Hypothesis Pr : (AP P<x<tollL P)%Z.
Lemma even_row : exists G b,lin3x03_mid.cutRow n m t=(markerAt 2 C,G,None,b) /\ lin3yb1_mslot.evenSlot P G b.
Proof.
 destruct cz as (E & T). pose proof (Nat.div_mod_eq C 2) as D. assert (T02:t=0 \/ t=2) by lia. destruct T02 as [T0|T2];rewrite E.
 - rewrite T0. replace (4*m+12+0) with (4*m+12) by lia. destruct (lin3yb1_mslot.slot_zero n m k7 (lin3yb1_own.own_depth n z Kz K9) (fun q H=>lim q ltac:(lia))) as (G & b & R & S & _). exists G,b. split;assumption.
 - rewrite T2. replace (4*m+12+2) with (4*m+14) by lia. destruct (lin3yb1_mslot.slot_two n m k7 (fun q H=>lim q ltac:(lia))) as (G & b & R & S & _). exists G,b. split;assumption.
Qed.
Lemma even_prices : forall j,j<S C/2 -> (lin3e573_order.valueAt (d0 k) (r0 k) C j<=AP P)%Z.
Proof.
 intros j J. destruct (lin3h70_root.bottom_readyL true k (PeanoNat.Nat.lt_le_incl _ _ k7)) as [V Rap]. destruct (lin3x10_root.half_even C Ev) as [E1 E2]. rewrite E2 in J.
 destruct (lin3e664_prefix.usable (d0 k) (r0 k) C V) as (Mw & _ & Bounds).
 assert (Eq:lin3e659_bound.wideMarker (d0 k) (r0 k) C=C/2).
 { destruct (lt_dec (lin3e659_bound.wideMarker (d0 k) (r0 k) C) (C/2)) as [H|H];[exfalso|lia].
   pose proof (proj1 (lin3e695_edge.first_iff (d0 k) (r0 k) C V Rap) (or_introl H)) as W. pose proof (proj2 Pr) as W2. unfold lin3yb1_mnum.lx in W2. rewrite E1 in W2.
   change (tollL P<=lin3e573_order.valueAt (d0 k) (r0 k) C (C/2))%Z in W. lia. }
 rewrite Eq in Bounds. exact (proj2 (Bounds j J)).
Qed.
Theorem even_law : lawful.
Proof.
 pose proof k7 as K. destruct (lin3yb1_mnum.lx_nums k C K over c1) as (Rg & _). pose proof floor as Fo. destruct room_f as (Rm & Uf). pose proof room_a as Ra. set (f:=ff k) in *.
 pose proof (lin3e774_residue.scale_pos f) as F0. destruct even_row as (G & b & Er & Sa).
 assert (H:(x+8*Z.of_N (LpN f)<=tollL P)%Z).
 { pose proof (lin3e17_law.LpN_Z f) as Lf. fold (scale (S f)) in Lf. rewrite lin3e774_residue.scaleS in Lf.
   pose proof (lin3yb1_mnum.lx_toll k C K over c1 Ra (8*Z.of_N (LpN f)) ltac:(lia) ltac:(lia) (proj2 Pr)) as Nt. lia. }
 pose proof (lin3yb1_mway.drop_even n C K over c1 Pr) as (Kb & Dk & _). change (dP (d0 k)) with P in Kb,Dk.
 destruct (lin3yb1_mread.read_even k f x G b _ K Rg Fo Sa (proj1 Pr) H Kb Dk) as (Rd & Gr).
 exact (law_from _ _ _ _ _ _ Er (lin3yb1_mway.visit_even n C K over Ev c1 Pr G b (proj1 Sa) (proj1 (proj2 Sa))) Rd Gr even_prices).
Qed.
End Even.
Theorem miss_odd : lin3yb1_root.ROOT_miss_odd k -> lawful.
Proof. intros (O & _ & Pr). exact (odd_law O Pr). Qed.
Theorem miss_even : lin3yb1_root.ROOT_miss_even k -> lawful.
Proof. intros (E & Pr & _). exact (even_law E Pr). Qed.
End Miss.
End lin3yb1_mroot.

Module lin3yb1_edge5.
(* The root C = 4m+15 with 15 A <= 352 X, in the level's own date and price (A = 12P+16+4 rootX): edge_part gives edgeRootAt. *)
Import lin3r_rules lin3e41_tow lin3e20_zone lin3e35_kap lin3e221_loop lin3e223_place.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation upn n := (upperP (level n)).
Local Notation rootC := lin3yb1_own.rootC.
Local Notation rootT := lin3yb1_own.rootT.
Local Notation rootX := lin3yb1_root.rootX.
Local Notation xE N m := (@lin3h15_e505_pay.exitPay true (level N) (lin3x03_mid.cutDate m 3) (S (S (2*m+4+2)))).
Definition edgeR (N m:nat) : Prop := lin3yb1_edge1.edgeRootAt N m /\ (0<=xE N m)%Z.
Theorem edge_part N m : 7<=level N -> rootC (level N)=4*m+15 -> S (rootC (level N))<lastTurnL (level N) ->
 (15*lin3e772_index.chargeAt (upn N) (rootX (level N))<=352*4^Z.of_nat (upn N))%Z -> edgeR N m.
Proof.
 intros K EC Late Hi. set (k:=level N) in *. pose proof (lin3yb1_own.own_over k K) as F. assert (Ec:rootC k=lin3x03_mid.cutDate m 3) by (unfold lin3x03_mid.cutDate;lia).
 unfold lin3yb1_root.rootX in Hi. rewrite Ec in *. assert (Odd:lin3x03_mid.cutDate m 3 mod 2=1) by (replace (lin3x03_mid.cutDate m 3) with (1+(2*m+7)*2) by (unfold lin3x03_mid.cutDate;lia);rewrite Nat.Div0.mod_add;reflexivity).
 pose proof (lin3yb1_low.merge_all k (lin3x03_mid.cutDate m 3)) as Pr. cbv zeta in Pr. specialize (Pr K F Odd Hi).
 pose proof (lin3xf3_root.third_price N m K) as Px. rewrite (lin3xf3_num.Dt m) in Px. fold k in Px.
 destruct (lin3xf3_root.third_mark m) as [Mk _]. rewrite (lin3xf3_num.Dt m) in Mk. rewrite Mk,Px in Hi.
 assert (X0:(0<=xE N m)%Z).
 { fold k. rewrite <-Px. destruct (lin3h70_root.bottom_readyL true k (PeanoNat.Nat.lt_le_incl _ _ K)) as (Vi & _).
   refine (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 Vi))))) (lin3e669_align.floor_value _ _ (lin3x03_mid.cutDate m 3) (S (S (2*m+4+2))) Vi _)). unfold lin3x03_mid.cutDate. clear. lia. }
 split;[|exact X0]. destruct F as (Lim & Over). split;[exact Lim|]. split;[exact Over|]. split;[exact Pr|]. split;[|exact Late].
 fold k. unfold lin3e772_index.chargeAt in Hi. exact Hi.
Qed.
Definition edge3 (k:nat) : Prop := rootT k=3 /\ ~lin3yb1_root.rootPays k /\ (15*lin3e772_index.chargeAt (upperP k) (rootX k)<=352*4^Z.of_nat (upperP k))%Z.
End lin3yb1_edge5.

Module lin3yb1_ladder3.
(* The ladder at the line's root C = 4m+15, price x at most AP with 352 X < 15 A.  X = 4^P, A = 12P+16+4x.
   slot_exact : the slot at C is (Some (train_cost P b c), Some gf), b = lx k (4m+13), c = lx k (4m+14);
   read_word  : the pass reads cascadeBack P j over it when the fee's rest holds the word of size 2P+2;
   read_zero7, read_take7 : rung 0, the rest with a small room, or a rung of the KE ladder takes it;
   high_three : the root has a law (lin3yb1_mroot.lawful).   The visit is lin3xy3_ladder.visit_low. *)
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3d25_window lin3e9_unit lin3e221_loop lin3e223_place lin3h05_origin lin3e512_turn
 lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr lin3e525_tick lin3h15_base lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate lin3b1_jump
 lin3e35_hcr lin3e35_kap lin3e15_ucls lin3e11_inv lin3e8_arith lin3e9_inv.
Local Open Scope nat_scope.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation scale := lin3e774_residue.scale.
Local Opaque lin3e227_relay.balanceAt.
Local Notation low n := (lin3e257_measured.lowD (level n) 3).
Local Notation seed n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation lx := lin3yb1_mnum.lx.
Local Notation backB := lin3yb1_mway.backB.
Local Notation P n := (upperP (level n)).
Local Notation X n := (4^Z.of_nat (upperP (level n)))%Z.
Import lin3xu2_core lin3xu2_row lin3e775_walk.
Local Notation firstOverL := lin3h68_root.firstOverL.
Local Notation charge := lin3e772_index.chargeAt.
Local Notation AP := lin3e9_unit.AP.
Local Notation train := lin3e271_full.train_cost.
Local Notation early := lin3e722_price.earlyPrice.
Local Notation FV := lin3f27_link.FV.
Local Notation readAt := lin3yb1_mread.readAt.
Local Opaque lin3xw8b_num.thinF.
Lemma outR_lx ka v j : 7<=ka -> j=markerAt 2 v -> lin3e257_gate.outR (lin3e257_measured.lowD ka 3) (@due true ka v) j=lx ka v.
Proof. intros K ->. unfold lin3yb1_mnum.lx. rewrite (lin3h70_root.bottom_priceL true ka v _ ltac:(lia)). symmetry. exact (@lin3h15_e505_pay.mark_out true ka v _ ltac:(lia)). Qed.
Theorem slot_exact n m : 7<=level n -> (forall Q,Q<=4*m+14 -> @rootLimit true (level n) Q) -> exists gf,
 lin3x03_mid.cutRow n m 3=(markerAt 2 (4*m+15),sixGap (P n),Some (train (P n) (lx (level n) (4*m+13)) (lx (level n) (4*m+14))),Some gf) /\
 early (P n) (lx (level n) (4*m+13)) /\ early (P n) (lx (level n) (4*m+14)) /\ lin3h97_link.pairOK (P n) (train (P n) (lx (level n) (4*m+13)) (lx (level n) (4*m+14))) gf.
Proof.
 intros K H.
 assert (E:lin3x03_mid.cutRow n m 3=@advance true (level n) (S (S (2*((2*m+4)+2)))) (@advance true (level n) (S (2*((2*m+4)+2))) (@advance true (level n) (2*((2*m+4)+2))
   (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true (level n) (2*m+4)))))) by reflexivity.
 rewrite lin3x17_rootq.three_adv in E.
 pose proof (proj1 (lin3x17_rootq.root_slot n m K H)) as Sl. rewrite E in Sl|-*. clear E. change (dP (low n)) with (P n) in Sl. cbn [lin3i42_link.botOKG] in Sl. destruct Sl as (_ & _ & Pr).
 destruct (lin3h99_price.tops (2*m+4)) as (_ & _ & _ & _ & T5). destruct (lin3h99_price.tops ((2*m+4)+2)) as (_ & T6 & _).
 pose proof (lin3yb1_mslot.early n K (S (2*((2*m+4)+2))) (S ((2*m+4)+2)) _ H ltac:(lia) ltac:(lia) ltac:(rewrite T5;f_equal;lia)) as Pb.
 pose proof (lin3yb1_mslot.early n K (S (S (2*((2*m+4)+2)))) (S ((2*m+4)+2)) _ H ltac:(lia) ltac:(lia) ltac:(rewrite T6;f_equal;lia)) as Pc.
 assert (V1:lin3e257_gate.outR (low n) (@due true (level n) (S (2*((2*m+4)+2)))) (S ((2*m+4)+2))=lx (level n) (4*m+13)).
 { replace (S (2*((2*m+4)+2))) with (4*m+13) by lia. apply outR_lx;[exact K|]. unfold lin3e259_index.markerAt. apply (Nat.div_unique _ 2 _ 0);lia. }
 assert (V2:lin3e257_gate.outR (low n) (@due true (level n) (S (S (2*((2*m+4)+2))))) (S ((2*m+4)+2))=lx (level n) (4*m+14)).
 { replace (S (S (2*((2*m+4)+2)))) with (4*m+14) by lia. apply outR_lx;[exact K|]. unfold lin3e259_index.markerAt. apply (Nat.div_unique _ 2 _ 1);(clear;lia). }
 eexists. split;[|split;[rewrite <-V1;exact Pb|split;[rewrite <-V2;exact Pc|rewrite <-V1,<-V2;exact Pr]]].
 rewrite <-V1,<-V2. f_equal. f_equal. f_equal. unfold lin3e259_index.markerAt. rewrite Nat.sub_diag,Nat.add_0_l. apply (Nat.div_unique _ 2 _ 0);lia.
Qed.
Section Rung.
Variables (n C j:nat) (b c:Z) (gf:N).
Local Notation k := (level n).
Local Notation p := (upperP (level n)).
Local Notation x := (lx (level n) C).
Local Notation g := (train (upperP (level n)) b c).
Hypothesis K : 7<=k.
Hypothesis F : firstOverL true k C.
Hypothesis Odd : C mod 2=1.
Hypothesis Cap : (x<=AP p)%Z.
Hypothesis J : k+5+j<p.
Hypothesis J2 : j<=p/2.
Hypothesis On : onStrip p j x.
Hypothesis Eb : early p b.
Hypothesis Ec : early p c.
Hypothesis Pok : lin3h97_link.pairOK p g gf.
Local Notation Br := (backB (fun q=>cascadeBack q j) p x (Some g) (Some gf)).
Lemma c_one : 1<=C. Proof. pose proof (Nat.div_mod_eq C 2). lia. Qed.
Lemma reg_a : lin3e42_fast.RegA p. Proof. exact (lin3e42_fast.regA_PL k 1 ltac:(lia)). Qed.
Lemma fee_top : (Z.of_N g<=64*lin3e93_sweep.p4 (Pnx p))%Z.
Proof.
 destruct (lin3yb1_mnum.lx_nums k C K F c_one) as (Rg & Ch & M4 & _).
 pose proof (lin3e722_place.good_fee p b c reg_a M4 Eb Ec) as (Fu & _). change (Z.to_N _) with g in Fu. pose proof (lin3f27_link.p4_nonneg (Pnx p)). lia.
Qed.
Lemma windowed_x : lin3xu2_seed.windowed p (k+5) x.
Proof. exact (lin3xu2_enter.windowed_root k x ltac:(clear - K;lia) (lin3yb1_mnum.lx_res k C K F c_one)). Qed.
(* the older word, after the fee's word was read with residue 1 *)
Lemma older y e1 : Pnx p+36<=y -> y+4*p+13<=lin3e714_train.limit p -> lin3e714_reserve.margin (9+1) (lin3e93_sweep.p4 (Pnx p)) lin3e93_sweep.K1 (1-1) (y+2*p+6+1) 1 e1 ->
 exists o l e,lin3i03_meter.StepM e1 o l e /\ lin3i42_link.stateG 10 (Pnx p) (FV,3) (y+(4*p+13)) e /\ forall X,den (runsB p (Some gf) X) 0inf=o (den X 0inf).
Proof.
 intros Y Lim M1. destruct (lin3yb1_mnum.lx_nums k C K F c_one) as (Rg & Ch & M4 & _). pose proof (proj1 Rg) as Big. destruct Pok as (_ & Pb & _ & Rb).
 pose proof (lin3f27_link.limit_mono p (Pnx p) ltac:(unfold Pnx;lia)) as Lm.
 destruct (lin3xu3_core.lone_word (9+1) p 0 (y+2*p+6+1) e1 gf ltac:(clear;lia) ltac:(clear;lia) ltac:(clear - Big;lia) M4 Ch ltac:(clear - Big Y;lia) ltac:(clear - Big Lim;lia) Pb Rb M1) as (e & It & End).
 do 2 eexists. exists e. split;[exact (lin3xu3_core.itemX 1 _ _ _ It)|]. split.
 - replace (y+(4*p+13)) with (y+2*p+6+1+0+(2*p+3)+3) by lia. exact End.
 - intro X. rewrite <-lin3f23_bottom.frozen_rear. reflexivity.
Qed.
Theorem read_word : (150*charge p (lowered p j x)<=3999*scale p)%Z -> readAt p Br FV (4*p+13).
Proof.
 intros W y s Y Lim Fr. destruct (lin3yb1_mnum.lx_nums k C K F c_one) as (Rg & Ch & M4 & X3 & X0).
 pose proof (lin3xy3_ladder.slot_low n C K F Odd Cap) as Sl.
 pose proof (lin3xy3_read.room_zero p (k+5) j x Rg Ch M4 X3 ltac:(lia) J J2 windowed_x X0 Cap Sl On b c reg_a Eb Ec W) as Rm.
 destruct (lin3xy3_read.low_read p (k+5) j x Rg Ch M4 X3 ltac:(lia) J J2 windowed_x X0 Cap Sl On 1 9 g 1 y s ltac:(lia) ltac:(lia) fee_top Rm ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia) Y ltac:(lia) Fr) as (o1 & l1 & e1 & R1 & M1 & D1).
 destruct (older y e1 Y Lim M1) as (o2 & l2 & e2 & R2 & M2 & D2).
 do 3 eexists. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ R1 R2)|]. split;[exact M2|]. intro X. unfold lin3yb1_mway.backB. rewrite D1,D2. reflexivity.
Qed.
End Rung.
(* rung 0, the fee's rest taken by a small room or by a rung of the KE ladder *)
Definition restOf (p:nat) (x:Z) (g:N) : N := let '(_,(q,n,T,_)):=cascade p 0 x in Z.to_N (Z.of_N g-4-shortCost q n T).
Section Zero.
Variables (n C:nat) (b c:Z) (gf:N).
Local Notation k := (level n).
Local Notation p := (upperP (level n)).
Local Notation x := (lx (level n) C).
Local Notation g := (train (upperP (level n)) b c).
Hypothesis K : 7<=k.
Hypothesis F : firstOverL true k C.
Hypothesis Odd : C mod 2=1.
Hypothesis Cap : (x<=AP p)%Z.
Hypothesis J : k+5+0<p.
Hypothesis On : onStrip p 0 x.
Hypothesis Eb : early p b.
Hypothesis Ec : early p c.
Hypothesis Pok : lin3h97_link.pairOK p g gf.
Local Notation Br := (backB (fun q=>cascadeBack q 0) p x (Some g) (Some gf)).
Lemma facts0 : let '(ws,(q,n,T,v)):=cascade p 0 x in
 length ws=0 /\ 1<=n<=p /\ q=p-0+(p-n) /\ Forall (lin3xv7_read.markFit p) (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v])) /\
 lin3xv7_read.markFit p (Z.to_N (shortToken q n T-2)) /\ lin3e105_skel.rN (Z.to_N (shortToken q n T-2))=0 /\
 (0<=shortCost (p+(p-n)) n T<=274*(scale p*scale p))%Z /\ (shortCost (p+(p-n)) n T mod 4=0)%Z /\
 (n,T)=fst (lin3e775_law.priceSeek p (lowered p 0 x)) /\ lin3xu3_num.stopAt p n T.
Proof.
 destruct (lin3yb1_mnum.lx_nums k C K F (c_one n C 0 K Odd J ltac:(lia))) as (Rg & Ch & M4 & X3 & X0).
 exact (lin3xy3_read.low_facts p (k+5) 0 x Rg Ch M4 X3 ltac:(lia) J ltac:(lia) (windowed_x n C 0 K F Odd J ltac:(lia)) X0 Cap (lin3xy3_ladder.slot_low n C K F Odd Cap) On).
Qed.
Theorem rest_res : (lin3xw8_pick.needR p=8*Z.of_N (LpN (2*p+2))-6*Z.of_nat p-4)%Z -> ((0<Z.of_N (restOf p x g))%Z -> ((Z.of_N (restOf p x g)-lin3xw8_pick.needR p) mod 4=1)%Z) /\ (Z.of_N (restOf p x g)<=64*lin3e93_sweep.p4 (Pnx p))%Z.
Proof.
 intro Ne. destruct (lin3yb1_mnum.lx_nums k C K F (c_one n C 0 K Odd J ltac:(lia))) as (Rg & Ch & M4 & _).
 pose proof (lin3e724_tok.gold p _ _ (reg_a n C 0 K Odd J ltac:(lia)) M4 Eb Ec) as (_ & F1). change (lin3e271_full.train_cost p _ _) with g in F1. pose proof (fee_top n C 0 b c K F Odd J ltac:(lia) Eb Ec) as Gu.
 assert (Md:exists zz,Z.of_nat p=(4*zz)%Z). { apply Nat.Lcm0.mod_divide in M4. destruct M4 as [zz Ez]. exists (Z.of_nat zz). lia. }
 pose proof facts0 as Fa. unfold restOf. destruct (cascade p 0 x) as [ws [[[q n1] T] v]]. destruct Fa as (_ & _ & Q & _ & _ & _ & Cb & C4 & _).
 replace q with (p+(p-n1)) by lia. set (cost:=shortCost (p+(p-n1)) n1 T) in *.
 split.
 - intro Pos. rewrite Z2N.id in * by (clear - Pos cost;lia). destruct Md as (zz & Md). clear - F1 C4 Ne Md. lia.
 - destruct (Z_le_gt_dec 0 (Z.of_N g-4-cost)) as [H|H];[rewrite Z2N.id by exact H;lia|pose proof (lin3f27_link.p4_nonneg (Pnx p));lia].
Qed.
Theorem read_zero7 : lin3xw8b_num.room7 p (restOf p x g) 1 -> readAt p Br FV (4*p+13).
Proof.
 intros Rm y s Y Lim Fr. destruct (lin3yb1_mnum.lx_nums k C K F (c_one n C 0 K Odd J ltac:(lia))) as (Rg & Ch & M4 & X3 & X0). pose proof (proj1 Rg) as Big.
 pose proof facts0 as Fa. unfold restOf in Rm. destruct (cascade p 0 x) as [ws [[[q n1] T] v]] eqn:Ec0. destruct Fa as (Len & N & Q & All & Tk & T0 & _).
 assert (Lm:length (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v]))=1) by (rewrite length_map,length_app;cbn [length];lia).
 destruct (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v])) as [|m0 ms] eqn:Em;[discriminate|].
 destruct (lin3xw8b_read.read_drop7 1 9 p m0 ms (2*p+2) _ _ 1 y s ltac:(clear;lia) ltac:(clear - Big;lia) ltac:(unfold lin3f10_guard.rOK;(clear;lia)) ltac:(unfold lin3f10_guard.rOK;(clear;lia)) All Tk T0 eq_refl ltac:(rewrite Lm;(clear;lia)) Rm Y Lim Fr) as (o1 & l1 & e1 & R1 & M1 & D1).
 destruct (older n C 0 b c gf K F Odd J ltac:(lia) Pok y e1 Y Lim M1) as (o2 & l2 & e2 & R2 & M2 & D2).
 do 3 eexists. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ R1 R2)|]. split;[exact M2|]. intro X.
 unfold lin3yb1_mway.backB,cascadeBack. rewrite Ec0. unfold dropped,shortTape. rewrite Em. replace (q+n1+3) with (S (2*p+2)) by lia. rewrite D1,D2. reflexivity.
Qed.
Theorem read_take7 : lin3xw8b_num.rung_takes p (restOf p x g) -> readAt p Br FV (4*p+13).
Proof.
 intros (w & Wh & CB & Eb7) y s Y Lim Fr. rewrite <-(N2Z.inj_mul 6) in Wh. destruct (lin3yb1_mnum.lx_nums k C K F (c_one n C 0 K Odd J ltac:(lia))) as (Rg & Ch & M4 & X3 & X0). pose proof (proj1 Rg) as Big. destruct Pok as (_ & Pb & _ & Rb).
 pose proof facts0 as Fa. unfold restOf in CB,Eb7. destruct (cascade p 0 x) as [ws [[[q n1] T] v]] eqn:Ec0. destruct Fa as (Len & N & Q & All & Tk & T0 & _).
 destruct ws as [|w0 ws];[|discriminate Len]. cbn [List.app List.map] in All. inversion_clear All as [|? ? Hm _].
 set (g1:=Z.to_N (Z.of_N g-4-shortCost q n1 T)) in *.
 destruct (lin3xw8b_read.read_coll7 1 9 p (Z.to_N (v-2)) (Z.to_N (shortToken q n1 T-2)) g1 gf w y s ltac:(clear;lia) ltac:(clear - Big;lia) M4 Ch
   ltac:(unfold lin3f10_guard.rOK;(clear;lia)) ltac:(unfold lin3f10_guard.rOK;(clear;lia)) Hm Tk T0 Wh CB Eb7 Pb Rb ltac:(clear - Big Y;lia) Lim Fr) as (o & l & e & S1 & Me & D).
 exists o,l,e. split;[exact S1|]. split.
 - unfold lin3i42_link.stateG. cbn [fst snd lin3f27_link.fK lin3h97_link.sH]. replace (y+(4*p+13)) with (y+4*p+13) by (clear;lia). exact Me.
 - intro X. unfold lin3yb1_mway.backB,cascadeBack. rewrite Ec0. unfold dropped,shortTape. cbn [List.app List.map].
   replace (q+n1+3) with (2*p+3) by lia. exact (D X).
Qed.
End Zero.
Lemma rest_is P b c x : 1<=P -> (lin3e775_seed.lowStart P x<0)%Z -> restOf P x (train P b c)=Z.to_N (Z.of_N (train P b c)-4-shortCost P P (lin3e775_seed.lowStart P x)).
Proof.
 intros P1 Ls. unfold restOf,lin3xu2_core.cascade,lin3e775_law.priceSeek. rewrite (lin3xx1_rest.seek_any P _ _ P1 Ls). cbn [lin3xu2_fall.later]. rewrite Nat.sub_diag,Nat.add_0_r. reflexivity.
Qed.
(* The law above 352 X *)
Theorem high_three n z : level n=z+7 -> 9<=level n -> level n mod 4=1 -> lin3yb1_own.rootT (level n)=3 -> (lx (level n) (lin3yb1_own.rootC (level n))<=AP (P n))%Z ->
 (352*X n<15*charge (P n) (lx (level n) (lin3yb1_own.rootC (level n))))%Z -> lin3yb1_mroot.lawful n.
Proof.
 intros Kz K9 K41 T3 Cap Lo. assert (K:7<=level n) by lia. pose proof (lin3yb1_own.own_eq n z Kz K9) as Ec. pose proof (lin3yb1_own.own_over (level n) K) as F.
 pose proof (lin3yb1_mroot.room_a n z Kz K9) as Ra. pose proof (lin3yb1_own.own_band n z Kz K9) as (B1 & _ & _ & _ & _ & B6).
 pose proof (lin3yb1_mroot.mark_half n z Kz K9) as Mh. pose proof (lin3yb1_mroot.law_from n z Kz K9 K41) as Law.
 set (C:=lin3yb1_own.rootC (level n)) in *. set (m:=lin3yb1_own.rootM (level n)) in *. rewrite T3 in Ec,Law. assert (EC:C=4*m+15) by lia. assert (Odd:C mod 2=1) by (rewrite EC;symmetry;apply (Nat.mod_unique _ 2 (2*m+7));lia).
 assert (C1:1<=C) by lia. assert (Hc:C/2=2*m+7) by (rewrite EC;symmetry;apply (Nat.div_unique _ 2 _ 1);lia).
 assert (Dm:(20*Z.of_nat (level n)+289<=Z.of_nat (2*m+6))%Z) by (revert B1 B6 EC Kz K9;generalize (4^(5+z)) C (level n);clear;intros;lia).
 pose proof (lin3e42_fast.regA_PL (level n) 1 ltac:(lia)) as Ra0. change (lin3e38_lvl.PL (level n) 1) with (P n) in Ra0.
 destruct (slot_exact n m K (fun Q H=>proj1 F Q ltac:(lia))) as (gf & Er & Eb & Eg & Pok). rewrite <-EC in Er.
 destruct (lin3xy3_ladder.rung_of (level n) C K F C1 Cap Lo) as (j & J1 & On). destruct (lin3xy3_ladder.rung_room (level n) j K J1) as (J & J2).
 destruct (lin3yb1_mnum.lx_nums (level n) C K F C1) as (Rg & Ch & M4 & X3 & X0). pose proof (proj1 Rg) as Big.
 assert (Pr:forall i,i<S C/2 -> (lin3e573_order.valueAt (low n) (seed n) C i<=AP (P n))%Z).
 { intros i I. destruct (lin3h70_root.bottom_readyL true (level n) (PeanoNat.Nat.lt_le_incl _ _ K)) as [V _]. pose proof V as (D & _ & Cp & _). pose proof (lin3yb1_mnum.mark_le C C1) as ML. destruct (lin3yb1_mway.half_mark n C K Odd) as (_ & _ & _ & _ & _ & Hm).
   exact (Z.le_trans _ _ _ (lin3e573_order.mark_order (low n) (seed n) C i C (markerAt 2 C) D Cp ltac:(clear - C I K41 Mh;lia) ltac:(clear - C ML;lia) (le_n _) ltac:(clear - C Hm I;lia)) Cap). }
 refine (Law _ _ _ _ FV (4*P n+13) Er (lin3xy3_ladder.visit_low n C j K F Odd Cap J On _ (Some gf) (lin3e776_enough.fee_enough (P n) _ _ (proj1 Ra0) (proj1 Eb) (proj1 Eg))) _ ltac:(lia) Pr).
 destruct (Z_le_gt_dec (150*charge (P n) (lowered (P n) j (lx (level n) C))) (3999*scale (P n))) as [W|W].
 - exact (read_word n C j _ _ gf K F Odd Cap J J2 On Eb Eg Pok W).
 - assert (J0:j=0). { destruct j as [|j];[reflexivity|exfalso]. pose proof (lin3xv7_three.rung_low (P n) (S j) _ Rg ltac:(clear - Big J1;lia) X3 Cap On ltac:(clear;lia)). lia. }
   subst j. replace (lowered (P n) 0 (lx (level n) C)) with (lx (level n) C) in W by (unfold lin3xu2_core.lowered;cbn [lin3xu2_seed.raise];symmetry;apply Z.sub_0_r).
   assert (Hi:(15*charge (P n) (lx (level n) C)<=472*X n)%Z).
   { pose proof (lin3e774_residue.scaleS (P n)) as S1. assert (Sp:scale (S (P n-1))=scale (P n)) by (f_equal;lia). clear - On S1 Sp Big. unfold lin3xu2_core.onStrip in On. cbn [lin3xu2_seed.raise] in On.
     unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt in *. change (4^Z.of_nat (P n))%Z with (scale (P n)). rewrite ?Sp,?S1 in On. lia. }
   unfold lin3e772_index.chargeAt in W,Hi,Lo. change (scale (P n)) with (X n) in W.
   assert (Ls:(lin3e775_seed.lowStart (P n) (lx (level n) C)<0)%Z) by (unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt;change (scale (P n)) with (X n);pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (P n)) ltac:(clear;lia) ltac:(clear - Big;lia));(clear - Big C Hi W X0 X3;lia)).
   destruct (lin3yb1_rest3.rest_num (P n) _ _ _ Ra0 Rg Ch (proj1 Eb) (proj1 (proj2 Eb)) (proj1 Eg) (proj1 (proj2 Eg)) X0 ltac:(pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (P n)) ltac:(clear;lia) ltac:(clear - Big;lia));(clear - Big C Hi W X0 X3;lia)) Hi) as (Rf & Pos).
   assert (Rs:restOf (P n) (lx (level n) C) (train (P n) (lx (level n) (4*m+13)) (lx (level n) (4*m+14)))=Z.to_N (lin3yb1_rest3.rf (P n) (lx (level n) (4*m+13)) (lx (level n) (4*m+14)) (lx (level n) C))) by (rewrite rest_is by (exact Ls || lia);rewrite Rf;reflexivity).
   pose proof (lin3yb1_rest3.need_two (level n) m K ltac:(rewrite <-Hc;exact Ra) Dm) as Nd.
   destruct (rest_res n C _ _ K F Odd Cap J On Eb Eg Nd) as (Res & Up).
   destruct (lin3xw8b_num.pick7 (P n) _ ltac:(clear - Big;lia) Nd Res Up) as [T|[R|R]].
   + exfalso. rewrite Rs in T. exact (lin3yb1_rest3.no_thin (level n) m K ltac:(rewrite <-Hc;exact Ra) Dm _ Pos T).
   + exact (read_zero7 n C _ _ gf K F Odd Cap J On Pok R).
   + exact (read_take7 n C _ _ gf K F Odd Cap J On Pok R).
Qed.
End lin3yb1_ladder3.

Module lin3yb1_stepM.
(* The line step over rows given as a map, for any root law, the root row growing by ex cells more than rowGrow.
   rootLawE ex : the interface of the root; ex = 0 rootLawM / rootLaw, ex = P+2 the paid unit below the marks (lin3xx9_sweep.rootLawG), ex = slack the deeper foot (lin3yb1_mlaw.rootLawX): lawE_M, lawE_G, lawE_X.
   step_ofE    : root law + rowsGivenM + exit + window with ex -> the level step.   win_late : five visits of the rows pay any ex up to 3P+10. *)
Import lin3r_rules lin3e41_tow lin3e20_zone lin3e35_kap lin3e221_loop lin3e223_place lin3ex6u_base lin3ya0_free lin3ya3_lstop lin3ya7_exit
 lin3ya7_roots lin3ya7_step lin3xy2_mid lin3xy2_sweep lin3b2_rle.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
(* Interface, root side: M = the word the call leaves, M1 = the word after the root's own visits *)
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Definition rootLawE (ex n m CR h:nat) (Br:list run->list run) (f:lin3i42_link.gfront) (M M1:list run->list run) : Prop :=
 readyAt n CR h /\ h<=CR/2+1 /\ lin3e725_tag.pricesFit (d0 n) (r0 n) CR h /\
 (forall FbN X c,lin3w09_root.callEnd n m FbN [] (M X) c -> exists c1,c -[tm]->* c1 /\ refusedAt n CR h (Br (M1 X)) FbN c1) /\
 lin3xx9_sweep.rootFootG ex n CR h Br f.
(* the root laws of lin3xy2_step, lin3xx9_sweep and lin3yb1_mlaw are such laws *)
Theorem lawE_M n m CR h Br f M M1 : lin3xy2_step.rootLawM n m CR h Br f M M1 -> rootLawE 0 n m CR h Br f M M1.
Proof.
 intros (A & B & C & W & F). split;[exact A|]. split;[exact B|]. split;[exact C|]. split;[exact W|].
 intros mm fr lo hi q s Um Nf G Lh Fr. rewrite Nat.add_0_r in G. unfold lin3xx9_sweep.footConcG. rewrite Nat.add_0_r. exact (F mm fr lo hi q s Um Nf G Lh Fr).
Qed.
Theorem lawE_G ex n m CR h Br f M : lin3xx9_sweep.rootLawG ex n m CR h Br f -> rootLawE ex n m CR h Br f M M.
Proof. intros (A & B & C & W & F). split;[exact A|]. split;[exact B|]. split;[exact C|]. split;[|exact F]. intros FbN X c H. exact (W FbN [] (M X) c H). Qed.
Theorem footE_X n CR h Br f : lin3yb1_mlaw.rootFootX n CR h Br f -> lin3xx9_sweep.rootFootG (lin3yb1_mlaw.slack n) n CR h Br f.
Proof.
 intros F mm fr lo hi q s Um Nf G Lh Fr. destruct (F mm fr lo (hi+lin3yb1_mlaw.slack n) q s Um Nf G (proj1 Lh) ltac:(clear - Lh;lia) Fr) as (o & l & e & q' & A & B & C & D & E). exists o,l,e,q'. split;[exact A|]. split;[exact B|]. split;[exact C|]. split;[clear - D;lia|exact E].
Qed.
Theorem lawE_X n m CR h Br f M : lin3yb1_mlaw.rootLawX n m CR h Br f -> rootLawE (lin3yb1_mlaw.slack n) n m CR h Br f M M.
Proof. intros (A & B & C & W & F). split;[exact A|]. split;[exact B|]. split;[exact C|]. split;[|exact (footE_X _ _ _ _ _ F)]. intros FbN X c H. exact (W FbN [] (M X) c H). Qed.
(* Interface, row side: the walk of all the rows, tied rows tz last *)
Definition rowsKE (ex n z CR mm qe:nat) (f:lin3i42_link.gfront) (g:nat) (B:list run->list run) (RowsP:list lin3f27_fold.rowD->Prop) : Prop := forall tz,RowsP tz ->
 winOK n z CR mm qe (g+(rowGrow (d0 n) (r0 n) CR mm+ex)) /\
 exists bb,lin3xv4_link.walkB 10 (Pnx (upn n)) f (F1,bb) (qe-(2*(3+z)+1)) (qe+(rowGrow (d0 n) (r0 n) CR mm+ex)) g (3+z) (fun X=>B (rowsRuns tz X)).
Theorem sweep_ofE ex n m z CR h Br f L fr qe g B B1 RowsP : level n=z+7 -> 2*(8*level n+64)<=CR -> CR<=L ->
 (valueAt (d0 n) (r0 n) L 0<=lin3e9_unit.AP (upn n))%Z ->
 rootLawE ex n m CR h Br f B B1 -> lineExit n (S L) fr qe -> fr<>FV -> rowsKE ex n z CR (S L) qe f g B1 RowsP ->
 sweepM n m z B RowsP.
Proof.
 intros Kz Big Late Zero (RR & Hh & Tags & Way & Foot) Ex Nf RK. assert (K:7<=level n) by (clear - Kz;lia).
 unfold sweepM. intros FbN l P0 zn R c CE Pz Rw.
 set (tz:=lin3i42_end.tieRows l zn) in *. destruct (RK tz Rw) as ((Fl & Lw & Hh1 & Hc) & bb & Lk). cbv zeta in Fl,Lw,Hh1. set (len0:=3+z) in *. assert (Len:len0=3+z) by reflexivity.
 set (gr:=rowGrow (d0 n) (r0 n) CR (S L)+ex) in *.
 pose proof (lin3w03_size.root_floor (level n) z) as Rf0.
 assert (Lo:Pnx (upn n)+39<=qe) by (revert Fl Rf0;generalize (topT n z) qe (Pnx (upn n));clear;intros;lia).
 assert (Hi:qe+gr+3<=limit (upn n)) by (revert Hc;generalize qe gr g (limit (upn n));clear;intros;lia).
 destruct (guard_any n CR h L K RR Tags Late Zero Big fr qe (qe+ex) Nf Lo ltac:(clear - Hi;unfold gr in Hi;lia)) as (Gd & Pos & Pf).
 assert (Sg:savedAt n CR h (S L)+1<=gr).
 { unfold savedAt,gr,lin3f27_link.rowGrow. replace (S L-CR) with (S (L-CR)) by (clear - Late;lia). cbn [lin3e716_iter.savedCount].
   change (dP (d0 n)) with (upn n). generalize (S (L-CR)*(upn n+3)). intro. clear. lia. }
 destruct (Way FbN (runsZ P0 zn R) c CE) as (c1 & Run0 & Ref).
 rewrite (lin3i42_end.tie_runs l P0 zn R Pz) in Ref. fold tz in Ref.
 destruct (Ex CR h _ RR Big Pos Pf ltac:(revert Lo;unfold upperP,Pnx;clear;intros;lia) ltac:(clear - Hi Sg;lia) FbN c1 Ref) as (mid & Run1 & At).
 set (X:=runsZ (lin3f27_fold.liftP (length l) P0) (skipn (length l) zn) R) in *.
 set (Qe:=fun e:lin3e93_sweep.sst=>exists q2,2*topT n z<=q2<=16*topT n z /\
   lin3i42_link.stateG (10+Z.of_nat len0) (lin3f27_fold.liftP len0 (Pnx (upn n))) (F1,bb) q2 e).
 unfold rearAt in At.
 match type of At with lin3i03_meter.metAt _ _ _ (den ?B) _ =>
  assert (St:forall s,lin3h97_link.frontS 9 (upn n) fr (qe+savedAt n CR h (S L)) s -> exists ob len e,lin3i03_meter.StepM s ob len e /\ Qe e /\
    den B 0inf=ob (den X 0inf)) end.
 { intros s F.
   destruct (Foot (S L) fr qe qe qe s ltac:(clear - Late;lia) Nf Gd ltac:(clear;lia) F) as (o1 & l1 & e1 & q1 & Run2 & M1 & W1 & W1' & V1 & D1).
   fold gr in W1'.
   destruct (Lk q1 e1 ltac:(unfold len0;clear - W1 W1' Fl;lia) M1) as (o2 & l2 & e2 & q2 & Run3 & M2 & W2 & W2' & D2).
   do 2 eexists. exists e2. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run2 Run3)|]. split.
   - exists q2. split;[|exact M2]. unfold len0 in W2. revert Lw Hh1 W1 W1' V1 W2 W2'.
     generalize (topT n z) ((S L-CR)*(upn n+3)) g. clear. intros. lia.
   - cbv beta. rewrite D1,D2. reflexivity. }
 destruct (lin3i03_meter.met_step _ _ _ Qe _ (den X) mid St At) as (dst & Run & (e & W & G0 & t & (q2 & Hq2 & Fe) & Rp & Ec & Mt)).
 exists dst,q2,bb. split;[exact (evstep_trans _ _ _ _ Run0 (evstep_trans _ _ _ _ (progress_evstep _ _ _ Run1) Run))|].
 split;[exact Hq2|]. exists e,W,G0,t. exact (conj Fe (conj Rp (conj Ec Mt))).
Qed.
Theorem line_stepE ex lowa lowb n0 z hh rc cb m j lc lt qs hc P g B CR h Br f gr B1 L fr qe (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z+17<=Z.of_nat z+17)%Z ->
 lin3v23_low.handOKR lowa lowb n z hh rc cb ->
 9<=S k -> lin3ex6_open.openReady (S k) ->
 midOrbitM (S n) m j lc lt qs hc P g B ->
 2*(8*S k+64)<=CR -> CR<=L -> (valueAt (d0 (S n)) (r0 (S n)) L 0<=lin3e9_unit.AP (upn (S n)))%Z ->
 rootLawE ex (S n) m CR h Br f B B1 -> lineExit (S n) (S L) fr qe -> fr<>FV -> rowsKE ex (S n) (S z) CR (S L) qe f gr B1 (midT lt qs) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n) (S (S z)) false (lin3v05_end.Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k Ek K4 Z1 Zc Hand K17 Lf Orb Big Late Zero RL Ex Nf RK Start Run Out.
 refine (pair_step_lowSM lowa lowb n0 z hh rc cb m j lc lt qs hc P g B src dst0 Ek K4 Z1 Zc Hand K17 Lf Orb _ Start Run Out).
 refine (sweep_ofE ex (S n) m (S z) CR h Br f L fr qe gr B B1 _ _ Big Late Zero RL Ex Nf RK).
 change (level (S n)) with (S k). clear - Ek. lia.
Qed.
Theorem exit_restE ex z m CR h Br f gr B1 QE fr qe (src dst0:Q*tape) : let N:=S (S (S (S z))) in
 1<=z -> 9<=level N -> level N mod 4=1 -> lin3ex6_open.openReady (level N) -> 2*(8*level N+64)<=CR -> CR<=QE -> (valueAt (d0 N) (r0 N) QE 0<=lin3e9_unit.AP (upn N))%Z ->
 lineExit N (S QE) fr qe -> fr<>FV ->
 (exists lc lt qs hc P g B ts Bt,midOrbitM N m 80 lc lt qs hc P g B /\ rootLawE ex N m CR h Br (f,3) B B1 /\ (forall tz,midT lt qs tz -> tz=ts) /\ (forall X,B1 (rowsRuns ts X)=Bt X) /\ winOK N (S z) CR (S QE) qe (gr+(rowGrow (d0 N) (r0 N) CR (S QE)+ex)) /\
  (forall lo hi,Z.to_nat (10+Z.of_nat N-536870912)+(lin3f27_fold.liftP N (Pnx (upn N))+39)<=lo -> hi+gr+4<=limit (Pnx (upn N)) -> lin3xv4_link.walkB 10 (Pnx (upn N)) (f,3) (F1,3) lo hi gr N Bt)) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (S (S (S z))) z dst0 -> exists dst,src -[tm]->+ dst /\ entryF N (S (S z)) dst.
Proof.
 intros N Z1 K9 K41 Lf Big Late Zero Ex Nf (lc & lt & qs & hc & P & g & B & ts & Bt & Orb & RL & Sh & EB & Win & Lk) Start Run En. destruct En as (lowa & lowb & hh & rc & cb & Out & Hand).
 assert (Ek:level (S (S (S z)))=z+7) by (unfold level;clear;lia). assert (EN:level N=S z+7) by (unfold N,level;clear;lia).
 assert (K4:level (S (S (S z))) mod 4=0).
 { change (level N) with (S (level (S (S (S z))))) in K41. revert K41. generalize (level (S (S (S z)))). clear. intros k H. pose proof (Nat.div_mod k 4 ltac:(discriminate)). pose proof (Nat.div_mod (S k) 4 ltac:(discriminate)). pose proof (Nat.mod_upper_bound k 4 ltac:(discriminate)). lia. }
 refine (line_stepE ex lowa lowb (S (S z)) z hh rc cb m 80 lc lt qs hc P g B CR h Br (f,3) gr B1 QE fr qe src dst0 Ek K4 Z1 (Z.le_refl _) Hand K9 Lf Orb Big Late Zero RL Ex Nf _ Start Run Out).
 intros tz M. rewrite (Sh tz M). split;[exact Win|]. exists 3. destruct Win as (Fl & _ & _ & Hc). cbv zeta in Fl. apply (lin3xy2_step.walk_ext _ _ _ _ _ _ _ _ Bt);[exact EB|]. change (3+S z) with N. apply Lk.
 - pose proof (lin3i48_shape.scale_top (level N) (S z)) as St. change (3+S z) with N in St. rewrite St.
   assert (EZ:Z.of_nat N=(4+Z.of_nat z)%Z) by (unfold N;clear;lia). assert (EZ2:Z.of_nat (S z)=(1+Z.of_nat z)%Z) by (clear;lia). rewrite EZ. rewrite EZ2 in Fl.
   revert Fl. change (dP (lin3e584_row.profile (level N) (S (S z)))) with (topT N (S z)). generalize (topT N (S z)) qe. clear. intros. lia.
 - pose proof (lin3i49_form.limit_mono (upn N) (Pnx (upn N)) ltac:(clear;unfold Pnx;generalize (upn N);intro;lia)) as Lm. revert Hc Lm. change (S (S (S (S z)))) with N.
   generalize qe (limit (upn N)) (limit (Pnx (upn N))) gr (rowGrow (d0 N) (r0 N) CR (S QE)+ex). clear. intros. lia.
Qed.
Theorem step_ofE ex N z m CR QE QE' h Br f fr qe Ok (Fr:lin3f27_link.front->Prop) : N=S (S (S (S z))) -> 1<=z -> 9<=level N -> level N mod 4=1 -> lin3ex6_open.openReady (level N) -> 2*(8*level N+64)<=CR -> CR<=QE ->
 (valueAt (d0 N) (r0 N) QE 0<=lin3e9_unit.AP (upn N))%Z -> (forall B B1,Ok B B1 -> rootLawE ex N m CR h Br (f,3) B B1) -> Fr f -> lineExit N (S QE) fr qe -> fr<>FV ->
 lin3xy2_step.rowsGivenM N m CR QE' Ok Fr -> (forall gw,rowsGrow gw+rowGrow (d0 N) (r0 N) CR (S QE')<=8*topT N (S z) -> winOK N (S z) CR (S QE) qe (rowsGrow gw+(rowGrow (d0 N) (r0 N) CR (S QE)+ex))) ->
 lin3ya7_rest.stepFrom N.
Proof.
 intros EN Z1 K9 K41 Lf Big Late Zero RL Ff Ex Nf (lc & lt & qs & hc & P & g & B & B1 & ts & gr & Bt & Orb & HO & Sh & EB & ((gw & ->) & Gr) & Lk) Win src dst0 Start Run En. subst N.
 change (lin3x32_frame.lineEntry (S (S (S z))) (z-0) dst0) in En. rewrite Nat.sub_0_r in En.
 refine (exit_restE ex z m CR h Br f (rowsGrow gw) B1 QE fr qe src dst0 Z1 K9 K41 Lf Big Late Zero Ex Nf _ Start Run En).
 do 9 eexists. split;[exact Orb|]. split;[exact (RL B B1 HO)|]. split;[exact Sh|]. split;[exact EB|]. split;[exact (Win _ Gr)|]. intros lo hi. exact (Lk f lo hi Ff).
Qed.

(* The window with ex, from rows asked five visits later *)
Theorem win_late N z CR h QE qe ex : N=S (S (S (S z))) -> readyAt N CR h -> CR<=QE -> S QE<=2*upn N -> ex<=3*upn N+10 ->
 (forall ws,rowsGrow ws+rowGrow (d0 N) (r0 N) CR (S QE)<=8*topT N (S z) -> winOK N (S z) CR (S QE) qe (rowsGrow ws+rowGrow (d0 N) (r0 N) CR (S QE))) ->
 forall gw,rowsGrow gw+rowGrow (d0 N) (r0 N) CR (S (5+QE))<=8*topT N (S z) -> winOK N (S z) CR (S QE) qe (rowsGrow gw+(rowGrow (d0 N) (r0 N) CR (S QE)+ex)).
Proof.
 intros EN RR Late Q2 Ex Win gw Gr. pose proof (lin3yb1_mlaw.grow_later N CR h QE RR Late Q2) as G5.
 set (dum:=((d0 N,r0 N,0,0,(0,0%N,None,None)):lin3f27_fold.rowD)).
 assert (Ed:rowsGrow (dum::gw)=3*upn N+10+rowsGrow gw).
 { unfold dum. cbn [lin3f27_fold.rowsGrow]. unfold lin3f27_link.rowGrow. rewrite Nat.sub_0_r. cbn [lin3e716_iter.savedCount]. change (dP (d0 N)) with (upn N). change (0/2) with 0. clear. lia. }
 pose proof (Win (dum::gw) ltac:(rewrite Ed;clear - Gr G5;lia)) as W. rewrite Ed in W. unfold winOK in *. cbv zeta in *. clear - W Ex. lia.
Qed.
End lin3yb1_stepM.
