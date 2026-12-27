(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 e105_to_e107_skel e105_to_e707_train e110_to_h08_path e115_to_e362_gate e12_to_e17_bval e131_to_f44_vnil
 e17_to_f74_low e184_to_e227_upper e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie e213_to_e220_choice e213_to_e221_partial e232_to_e493_land
 e259_to_i38_budget e308_factor_to_test e331_pack_to_pack e33_to_e115_p10 e395_to_e761_measure e409_to_h50_bridge e448_to_f23_slots e450_to_xi2_site
 e457_to_i08_pass e477_to_f03_head e499_to_e512_hit e51_to_e93_frz e56_to_e57_ev e585_to_e684_depth e648_to_x93_return e650_to_xv4_visit
 e674_to_i47_put e678_to_e716_rear e687_to_x04_spent e708_to_x04_series e714_to_x04_gap e72_to_e76_stop e734_to_x03_tape e741_to_v11_wordall
 e742_to_v05_band e74_to_e196_spill e758_to_i03_fold e775_to_xu2_fall e77_to_perf_ta e82_to_e456_cap e84_to_e714_step e84_to_zq_form e89_to_e701_range
 f11_to_f80_f12_child f14_to_v04_gain f14_to_v07_marg f15_to_w59_price f17_to_h93_rows h94_to_x28_fser i04_to_v06_grow i05_to_w59_pinchs
 v04_band_to_bsite.
From L3 Require lin3e761_width.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3i47_metfront.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e37_lean lin3e137_cnt lin3e35_kap lin3e331_unit lin3e707_train lin3e714_reserve lin3e707_token
 lin3e223_place lin3e20_zone lin3e456_mar lin3e705_end lin3f01_trail lin3e96_ind lin3f27_link lin3e93_sweep lin3h97_link lin3f16_older lin3e714_train
 lin3e715_saved lin3i39_rows lin3e700_space lin3e705_gate lin3e710_exact lin3i03_meter.
Local Opaque lin3f01_enter.trailIndex headFits lin3e699_pin.measured.
Theorem met_entered_any M m b q c gs (R:list run) (src:Q*tape) :
 let P:=upperP (S m+2) in
 128<=P -> Forall (taggedGap P) gs -> 64<=q -> q+length gs<=limit P ->
 (c=3 \/ gs<>[]) ->
 lin3i44_pass.enteredM M m b q c (trailRuns gs R) src ->
 exists dst,src -[tm]->* dst /\ metAt M m (frontS 9 P (entryFront b) (q+length gs)) (den R) dst.
Proof.
 intros P P0 F Q Lim Cc En.
 refine (met_step M m _ _ _ (den R) src _ En).
 intros e Me.
 assert (M0:lin3e714_reserve.margin 9 (p4 P) (fK (entryFront b)) (sH (entryFront b)) q c e).
 { unfold lin3i39_walk.entryR in Me. fold P in Me. destruct b;exact Me. }
 assert (J:fK (entryFront b)<>KV) by (destruct b;discriminate).
 assert (Tr:exists d,vtrain e gs=Some d /\
   lin3e714_reserve.margin 9 (p4 P) (fK (entryFront b)) (sH (entryFront b)) (q+length gs) 3 d).
 { destruct Cc as [->|Ne].
   - exact (tagged_train 9 P _ _ gs ltac:(lia) P0 J F q e Q Lim M0).
   - destruct gs as [|g gs];[congruence|]. inversion F as [|? ? [X Tg] F'];subst. cbn [length] in Lim.
     destruct (scale_marker 9 P _ _ q c e g ltac:(lia) P0 ltac:(lia) J M0 X) as (a & E & A).
     rewrite Tg in A.
     destruct (tagged_train 9 P _ _ gs ltac:(lia) P0 J F' (S q) a ltac:(lia) ltac:(lia) A) as (d & V & D).
     exists d. cbn [vtrain length]. rewrite E. split;[exact V|].
     replace (q+S (length gs)) with (S q+length gs) by lia. exact D. }
 destruct Tr as (d & V & Md).
 do 2 eexists. exists d. split;[exact (trainM_ok _ _ _ V)|]. split;[exact Md|].
 rewrite trailRuns_den,markers. reflexivity.
Qed.
End lin3i47_metfront.

Module lin3v08_exit.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e787_visit lin3e137_cnt lin3e221_blocks lin3e35_kap lin3e787_site lin3e91_chain lin3e699_guard
 lin3e20_zone lin3e223_place lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3h94_fold lin3i16_three lin3i03_meter
 lin3i03_lead lin3i03_fold lin3e51_wakef lin3f01_enter lin3e221_full lin3e93_sweep lin3e77_real lin3e714_reserve.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured previousGaps.
Definition shortSize k u d := if Nat.even u then 3*PK k+10+u*(PK k+3)+d else 3*PK k+11+u*(PK k+3)+d.
Lemma turns_four n :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 k mod 4=3 -> 6<=k -> 4<=turnsLeft m (18+4*q+2).
Proof.
 intros m k q K4 K7.
 destruct (three_left n K4) as (_ & One). fold m in One.
 destruct (lin3v06_coarse.coarse_turn6 n (k-6) ltac:(unfold k in *;lia)) as (R4 & _ & _).
 fold k q m in R4.
 pose proof (Nat.pow_nonzero 4 (4+(k-6)) ltac:(lia)) as P0.
 unfold turnsLeft. rewrite One. apply Nat.div_le_lower_bound;lia.
Qed.
End lin3v08_exit.

Module lin3v04_mpass.
Import lin3e221_loop lin3e223_token lin3e368_origin lin3e35_kap lin3e223_place lin3e51_wakef lin3e220_choice lin3e93_sweep.
Definition mergePrice n q s mm :=
 let k:=level n in let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 let w:=lowerGap k j d (bigToken s mm) in let p:=2*PK k+3 in
 let g:=N.of_nat (countM k (j+2) (2+S d)+3) in
 let cr:=N.of_nat (residueM k (j+2) (2+S d) w) in
 lin3e105_skel.rN g=3 /\ (Z.of_N g<=64*p4 (upperP k))%Z /\
 bchk p cr=true /\ (p4 (upperP k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k))%Z.
End lin3v04_mpass.

Module lin3v08_full.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e787_visit lin3e137_cnt lin3e223_token lin3e224_rear lin3e308_test lin3e368_origin lin3e92_inv
 lin3e35_kap lin3e787_site lin3e91_chain lin3e699_guard lin3e20_zone lin3e223_place lin3e705_end lin3f01_site lin3e787_stop lin3e700_space
 lin3e712_rest lin3h94_fold lin3i16_three lin3i03_meter lin3i03_lead lin3i03_fold lin3e731_render lin3e136_foldv lin3e51_wakef lin3f01_enter
 lin3f15_child lin3e220_choice lin3v04_pass lin3e93_sweep.
Local Notation mergePrice := lin3v04_mpass.mergePrice.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured previousGaps.
Theorem merge_price n q s mm :
 let k:=level n in
 6<=k -> lastTurn k=q -> lin3v04_band.fullBand k q ->
 stopSpec k (20+8*(q+2)) (3+2*(q+2)) MergeTwo ->
 carryData k (20+8*q+8) (S (S (3+2*q))) s mm ->
 mergePrice n q s mm /\
 (let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
  let cr:=N.of_nat (residueM k (j+2) (2+S d) (lowerGap k j d (bigToken s mm))) in
  lin3e105_skel.rN (cr-bneed (2*PK k+3))=3).
Proof.
 intros k K7 Last B Test CD.
 assert (K:3<=k) by lia.
 pose proof (room_to_cross n K7) as Room. fold k in Room. rewrite Last in Room.
 destruct (turn_facts n q Room) as (_ & J & E & _). fold k in J,E.
 pose proof (lin3f16_gates.previous_gates k q K7 Last (proj1 Room)) as G.
 destruct (lin3f16_price.carried_token k _ _ s mm K G CD) as (T & T3).
 pose proof (four_valid _ _ _ E) as V.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test. destruct Test as (One & Two & _).
 pose proof (lin3v04_band.full_deficit k K7) as Def. cbv zeta in Def. rewrite Last in Def.
 specialize (Def B).
 set (j:=firstIndex false (18+4*q)) in *. set (d:=3+2*(q+2)) in *.
 assert (V2:valOKh k (j+2) (2+S d)) by (apply V;lia).
 destruct (lin3v04_gain.gain_res k (j+2) (S d) K V2 (proj2 Two)) as (G3 & _ & GU).
 destruct (lin3v08_bill.full_price k j d (bigToken s mm) K T T3 One Two V2 Def) as (Bc & Cr & Res).
 split;[|exact Res]. unfold mergePrice. cbv zeta. fold k j d.
 exact (conj G3 (conj (GU Def) (conj Bc Cr))).
Qed.
Theorem full_exit n q rear src :
 let m:=S n in let k:=level n in let d:=3+2*(q+2) in let i:=20+8*(q+2) in
 let h:=18+4*q+2 in let u:=turnsLeft m h in let b:=Nat.even u in
 k mod 4=3 -> 6<=k -> lastTurn k=q -> lin3v04_band.fullBand k q ->
 stopSpec k i (3+2*(q+2)) MergeTwo ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> 4<=u ->
 tailSite n q rear MergeTwo src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3e395_band.initial_width m (Fb1R m)) m
   (mergedR (p4 (upperP k)) b (3*PK k+10+u*(PK k+3)+S d) 3)
   (den (trailRuns (previousGaps k q) rear)) dst.
Proof.
 intros m k d i h u b K4 K7 Last B Test Room Room2 U4 (h' & a & t & g & R & TD & Pay & At).
 set (p:=2*PK k+3).
 pose proof Test as Test0. cbv beta iota zeta delta [stopSpec] in Test0.
 destruct Test0 as (_ & En & Bad). fold i d in En,Bad.
 destruct (three_left n K4) as (Ev & One). fold m in Ev,One.
 destruct (turn_facts n q Room) as (_ & J & _ & I0 & _). fold k in J,I0.
 destruct (index_facts k (18+4*q) 2 I0) as (_ & A4 & Xa & _ & _).
 fold h in A4,Xa.
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (merge_price n q s mm K7 Last B Test CD) as ((Rg & Cg & Bc & Cr) & Res).
 cbv zeta in Res. fold k in Rg,Cg,Bc,Cr,Res.
 rewrite J in HR,Hg,Rg,Cg,Bc,Cr,Res. fold i d in HR,Hg,Rg,Cg,Bc,Cr,Res.
 set (w:=lowerGap k i d (bigToken s mm)) in *.
 set (cr:=N.of_nat (residueM k (i+2) (2+S d) w)) in *.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 replace (S (S (18+4*q))) with h in Hh by (unfold h;lia).
 subst h' t. rewrite <-Hg in Rg,Cg.
 assert (N0:2*h+4<=cntA m false) by (unfold h;lia).
 rewrite <-Ea in Xa.
 destruct (met_final_foldO false n (Fb1R m) h a (S d) g R src Ev One Xa N0 At) as (c2 & R2 & F).
 destruct (met_pass_frontO false n (Fb1R m) h a (S d) g R c2 Ev One F) as (mid & R3 & Fr).
 assert (HI:den R 0inf=itemV (Bword (PK k) cr) (den O 0inf)).
 { rewrite HR. unfold cr. rewrite <-older_item,older_runs. reflexivity. }
 set (Qe:=fun e:sst=>mergedR (p4 (upperP k)) b (3*PK k+10+u*(PK k+3)+S d) 3 e).
 assert (St:forall s0,frontP m (Fb1R m) s0 -> exists ob len e,StepM s0 ob len e /\ Qe e /\
   den (rearRunsO false n h a (S d) g R) 0inf=ob (den O 0inf)).
 { intros s0 F0. rewrite Ea. unfold Qe.
   pose proof (merge_trailS n q (Fb1R m) g cr R O Ev One Room Room2 En Bad U4 Pay Cg Rg Bc Cr HI s0 F0) as T.
   cbv zeta in T. fold k in T. fold p in Res. fold p in T. rewrite Res in T. exact T. }
 destruct (met_step _ m (frontP m (Fb1R m)) Qe _ (den O) mid St Fr) as (dst & R4 & Md).
 exists dst.
 split;[exact (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ R2 R3) R4)|exact Md].
Qed.
End lin3v08_full.

Module lin3v08_fold.
Import lin3e659_bound lin3e257_measured lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e699_guard lin3e787_visit lin3e223_place lin3e35_kap
 lin3e705_end lin3e504_hist lin3e91_chain lin3e787_site lin3e712_rest lin3e93_sweep.
Local Notation foldW := lin3e395_band.initial_width.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate lin3e669_align.rootLen
 lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lastTurn lastRear previousGaps
 lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Definition uT n : nat := turnsLeft (S n) (18+4*lastTurn (level n)+2).
Definition frT n : lin3f27_link.front :=
 if Nat.even (uT n) then lin3f27_link.FE else lin3f27_link.F1.
Definition qeT n : nat :=
 let k:=level n in let q:=lastTurn k in let u:=uT n in let d:=3+2*(q+2) in
 if Nat.even u then 3*PK k+10+u*(PK k+3)+d else 3*PK k+10+u*(PK k+3)+S d.
Definition capT n i : Prop :=
 (foldW (S n) (Fb1R (S n))<=p4 (lin3e769_width.upperLimit (level (S n)) i false-7))%Z.
Local Transparent upperP.
Lemma k1_gaps n q0 (R:list run) (src:Q*tape) :
 let k:=level n in let q:=lastTurn k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 6<=k -> 64<=q0 -> q0+j<=lin3e714_train.limit (upperP k) ->
 lin3i44_pass.enteredM (foldW (S n) (Fb1R (S n))) (S n) true q0 3 (trailRuns (previousGaps k q) R) src ->
 exists dst,src -[tm]->* dst /\
  lin3i03_meter.metAt (foldW (S n) (Fb1R (S n))) (S n)
   (lin3h97_link.frontS 9 (upperP k) lin3f27_link.F1 (q0+j)) (den R) dst.
Proof.
 cbv zeta. intros K7 Q Lim En.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (Len & Tg). cbv zeta in Len.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim.
 rewrite <-Len in Lim.
 destruct (lin3i47_metfront.met_entered_any _ (S n) true q0 3 _ R src P0 Tg Q Lim (or_introl eq_refl) En)
   as (dst & Run & At).
 rewrite Len in At. exists dst. split;[exact Run|]. exact At.
Qed.
End lin3v08_fold.

Module lin3v08_size.
Import lin3e221_loop lin3e35_kap lin3e93_sweep.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate
 lin3e669_align.rootLen lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP
 lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns
 lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Theorem cap_step_two n i : 3<=n -> Nat.even (S n)=true -> lin3v08_fold.capT n i.
Proof.
 intros H He. unfold lin3v08_fold.capT.
 refine (Z.le_trans _ _ _ (lin3e761_width.odd_width (S n) _ He) _).
 rewrite lin3e93_sweep.p4_eq. apply Z.pow_le_mono_r;[lia|].
 pose proof (lin3i18_cap.scale_rel (S n) ltac:(lia)) as S1.
 pose proof (lin3i18_cap.alt_low (lin3e221_loop.level (S n)) i) as A.
 pose proof (lin3i18_cap.limit_low (lin3e221_loop.level (S n)) i false) as L.
 pose proof (lin3e681_scale.scale_large (lin3e221_loop.level (S n)) ltac:(unfold lin3e221_loop.level;lia)) as G.
 replace (lin3e221_loop.level (S n)) with (S n+4) in * by (unfold lin3e221_loop.level;lia).
 revert S1 A L G. generalize (lin3e35_kap.P0K (S n+4)) (lin3e56_memo.lp (lin3e72_ind.seqL (S n)))
   (lin3e584_plan.altitude (S n+4) i) (lin3e769_width.upperLimit (S n+4) i false). intros. lia.
Qed.
End lin3v08_size.

Module lin3v14_pinchm.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e37_lean lin3e137_cnt lin3e221_full lin3e221_blocks lin3e36_res lin3e35_kap lin3e96_ind lin3f01_enter
 lin3e478_moves lin3e331_unit lin3e707_train lin3e216_room lin3e93_sweep lin3e709_walk lin3e707_token lin3e223_place lin3e20_zone lin3h96_series
 lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3e700_space lin3f10_guard lin3i05_pinch
 lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3i39_walk lin3f14_child.
Local Opaque trailIndex headFits lin3e699_pin.measured.
Theorem met_merge_pinch n q Fb g R src :
 let m:=S n in let k:=level n in let i:=20+8*(q+2) in let t:=S (3+2*(q+2)) in
 let h:=18+4*q+2 in let a:=trailIndex k h in let u:=turnsLeft m h in
 let b:=negb (Nat.even u) in
 Nat.even m=false -> leftCount m=2 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 enables k (i+2) t -> ~mergeOK k (i+2) t -> 4<=u ->
 (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z ->
 tailAt n (Lres m Fb) h a t g R src ->
 exists dst qe c,src -[tm]->+ dst /\
  qe=sweep_size m+PK k+3+u*(PK k+3)+t /\
  (64<=qe /\ qe+4*PK k+16<=lin3e707_train.ceiling k) /\
  (b=false -> c=lin3e105_skel.rN g) /\
  (c=lin3e105_skel.rN g \/ c=4+lin3e105_skel.rN g mod 2) /\
  lin3i44_pass.enteredM (lin3i08_pass.startMeter m Fb) m b qe c R dst.
Proof.
 intros m k i00 t h a u b Ev Two Room Room2 En Bad U4 Pay Cap Start.
 exact (lin3zg_pinch.met_pinch n h a t Fb g R src Ev Two (lin3v04_series.merge_series n q g Room Room2 En Bad Pay) U4 Pay Cap Start).
Qed.
End lin3v14_pinchm.

Module lin3v14_pinchw.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e37_lean lin3e137_cnt lin3e221_full lin3e221_blocks lin3e35_kap lin3e700_space lin3e96_ind
 lin3f01_enter lin3e705_end lin3f01_trail lin3e707_train lin3f10_guard lin3e213_train lin3e216_room lin3e714_reserve lin3e707_token lin3e707_cost
 lin3e223_place lin3e20_zone lin3i03_meter lin3i39_walk lin3e731_render lin3e136_foldv lin3e51_wakef lin3e17_law lin3v04_frozen lin3e93_sweep.
Local Opaque trailIndex headFits lin3e699_pin.measured.
Theorem merge_pinch_word n q Fb g cr R Rr src :
 let ka:=level n in let m:=S n in let i:=20+8*(q+2) in let d:=3+2*(q+2) in
 let h:=18+4*q+2 in let a:=trailIndex ka h in let u:=turnsLeft m h in
 let b:=negb (Nat.even u) in let p:=2*PK ka+3 in
 Nat.even m=false -> leftCount m=2 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 enables ka (i+2) (S d) -> ~mergeOK ka (i+2) (S d) ->
 4<=u -> (L6K ka<=g)%N -> (Z.of_N g<=64*p4 (upperP ka))%Z -> lin3e105_skel.rN g=3 ->
 bchk p cr=true -> (p4 (upperP ka)<=Z.of_N (cr-bneed p)<=64*p4 (upperP ka))%Z ->
 den R 0inf=itemV (Bword (PK ka) cr) (den Rr 0inf) ->
 tailAt n (Lres m Fb) h a (S d) g R src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3i08_pass.startMeter m Fb) m
   (lin3v04_pass.mergedR (p4 (upperP ka)) b (lin3e456_mar.sweep_size m+3*PK ka+9+u*(PK ka+3)+S d)
     (lin3e105_skel.rN (cr-bneed p))) (den Rr) dst.
Proof.
 intros ka m i d h a u b p Ev Lc Room Count En Bad U4 Pay Cap Res Bc (Clo & Chi) HR Start.
 destruct (lin3v14_pinchm.met_merge_pinch n q Fb g R src Ev Lc Room Count En Bad U4 Pay Cap Start)
   as (mid & qe & c & Run & Sz & (Q64 & Qc) & Cf & Cc & En1).
 fold ka m in Sz,Qc,Cf,Cc,En1. fold h in Sz,Qc,Cf,Cc,En1. fold u in Sz,Qc,Cf,Cc,En1. fold b in Cf,Cc,En1.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (large_scale ka K) as (Big & B1 & B2).
 assert (PKe:PK ka=2*P0K ka+2) by reflexivity.
 assert (UPe:upperP ka=4*PK ka+8) by (unfold upperP,Pnx;lia).
 assert (Cl:lin3e707_train.ceiling ka=16*(P0K ka*P0K ka)+128*P0K ka+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. (clear - ka; lia). }
 set (Qe:=fun e:sst=>lin3v04_pass.mergedR (p4 (upperP ka)) b (qe+p+3) (lin3e105_skel.rN (cr-bneed p)) e).
 assert (St:forall s0,entryR 9 (p4 (upperP (S m+2))) b qe c s0 -> exists ob len e,StepM s0 ob len e /\ Qe e /\
   den R 0inf=ob (den Rr 0inf)).
 { intros s0 Me. change (S m+2) with ka in Me.
   assert (Hc:if b then (c=3 \/ c=5) /\ margin 9 (p4 (upperP ka)) K1 0 qe c s0
            else c=3 /\ margin 9 (p4 (upperP ka)) KE 1 qe c s0).
   { unfold entryR in Me. rewrite Res in Cf,Cc. destruct b.
     - split;[destruct Cc as [E|E];rewrite E;[left|right];reflexivity|exact Me].
     - split;[exact (Cf eq_refl)|exact Me]. }
   assert (Lim:qe+p+1<=lin3e714_train.limit (upperP ka)).
   { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe. unfold p. rewrite PKe in *. (clear - Big Cl Q64 Qc ka; nia). }
   assert (Qc2:qe+p+1<=(4*P0K ka+16)^2).
   { rewrite Nat.pow_2_r. unfold p. rewrite PKe in *. (clear - Big Cl Qc Res UPe ka; nia). }
   pose proof (small_cost (P0K ka) qe ltac:(clear - Big ka;lia) ltac:((clear - Big PKe Qc2 ka p; lia))) as V0.
   pose proof (small_cost (P0K ka) (qe+p) ltac:((clear - Big ka; lia)) ltac:(lia)) as V1.
   pose proof (small_cost (P0K ka) (qe+p+1) ltac:((clear - Big ka; lia)) ltac:((clear - Qc2 ka p; lia))) as V2.
   pose proof (LpN_Z p) as Lz. rewrite <-p4_eq,fourS in Lz.
   pose proof (compare_p4 (P0K ka) p ltac:(unfold p;(clear - Big PKe ka;lia))) as Cp.
   pose proof (compare_p4 p (upperP ka) ltac:(unfold p;(clear - Big PKe UPe ka; lia))) as Cu.
   destruct (frozen_entry 9 (upperP ka) (PK ka) b qe c s0 cr
     ltac:(unfold rOK;(clear; lia)) ltac:(clear - Big PKe UPe ka;lia) ltac:(fold p;(clear - Big PKe UPe ka p; lia)) ltac:((clear - Big PKe Sz U4 h ka m u; lia)) ltac:(fold p;exact Lim)
     ltac:(fold p;(clear - B1 Cp Lz V0 ka p; lia)) ltac:(fold p;(clear - B1 Cp Cu Lz ka p;lia)) Bc ltac:(fold p;(clear - B1 Clo Cp Cu V1 ka p;lia)) ltac:(fold p;(clear - B1 Chi Clo Cp Cu V2 ka p;lia)) Hc) as (e & E & Mf).
   fold p in Mf.
   do 2 eexists. exists e. split;[exact (vitemVM_ok _ _ _ E)|]. split.
   - unfold Qe,lin3v04_pass.mergedR. destruct b;exact Mf.
   - exact HR. }
 destruct (met_step _ m _ Qe _ (den Rr) mid St En1) as (dst & R4 & Md).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R4)|].
 unfold Qe in Md.
 replace (lin3e456_mar.sweep_size m+3*PK ka+9+u*(PK ka+3)+S d) with (qe+p+3) by (rewrite Sz;unfold p,d;(clear - ka m u;lia)).
 exact Md.
Qed.
End lin3v14_pinchw.

Module lin3v14_pinchs.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e787_visit lin3e137_cnt lin3e223_token lin3e35_kap lin3e787_site lin3e91_chain lin3e699_guard
 lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3i03_meter
 lin3e731_render lin3e136_foldv lin3f01_enter lin3f15_child lin3e220_choice lin3v04_pass lin3e93_sweep.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured previousGaps.
Theorem pinch_full_exit n q rear src :
 let m:=S n in let k:=level n in let d:=3+2*(q+2) in let i:=20+8*(q+2) in
 let h:=18+4*q+2 in let u:=turnsLeft m h in let b:=negb (Nat.even u) in
 k mod 4=2 -> 6<=k -> lastTurn k=q -> lin3v04_band.fullBand k q ->
 stopSpec k i (3+2*(q+2)) MergeTwo ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> 4<=u ->
 tailSite n q rear MergeTwo src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (mergedR (p4 (upperP k)) b (lin3e456_mar.sweep_size m+3*PK k+9+u*(PK k+3)+S d) 3)
   (den (trailRuns (previousGaps k q) rear)) dst.
Proof.
 intros m k d i h u b K4 K7 Last B Test Room Room2 U4 (h' & a & t & g & R & TD & Pay & At).
 set (p:=2*PK k+3).
 pose proof Test as Test0. cbv beta iota zeta delta [stopSpec] in Test0.
 destruct Test0 as (_ & En & Bad). fold i d in En,Bad.
 destruct (lin3i05_law.two_left n K4) as (Ev & Two). fold m in Ev,Two.
 destruct (turn_facts n q Room) as (_ & J & _ & I0 & _). fold k in J,I0.
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (lin3v08_full.merge_price n q s mm K7 Last B Test CD) as ((Rg & Cg & Bc & Cr) & Res).
 cbv zeta in Res. fold k in Rg,Cg,Bc,Cr,Res.
 rewrite J in HR,Hg,Rg,Cg,Bc,Cr,Res. fold i d in HR,Hg,Rg,Cg,Bc,Cr,Res.
 set (w:=lowerGap k i d (bigToken s mm)) in *.
 set (cr:=N.of_nat (residueM k (i+2) (2+S d) w)) in *.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 replace (S (S (18+4*q))) with h in Hh by (unfold h;lia).
 subst h' t. rewrite <-Hg in Rg,Cg.
 assert (HI:den R 0inf=itemV (Bword (PK k) cr) (den O 0inf)).
 { rewrite HR. unfold cr. rewrite <-older_item,older_runs. reflexivity. }
 rewrite Ea in At.
 pose proof (lin3v14_pinchw.merge_pinch_word n q (Fb1R m) g cr R O src Ev Two Room Room2 En Bad U4 Pay Cg Rg Bc Cr HI At) as T.
 cbv zeta in T. fold k m in T. fold p in Res. fold p in T. rewrite Res in T. exact T.
Qed.
End lin3v14_pinchs.
