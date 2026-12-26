From BusyCoq Require Individual62 TM.
From L3 Require lin3xp0_site lin3xp0_three.
From L3 Require lin3b2_rle lin3e136_foldv lin3e137_cnt lin3e20_zone lin3e220_choice lin3e221_loop lin3e223_place lin3e223_token lin3e35_kap lin3e368_origin lin3e36_res lin3e456_mar lin3e699_guard lin3e700_space lin3e705_end lin3e712_rest lin3e731_render lin3e787_stop lin3e91_chain lin3e93_sweep lin3f01_enter lin3f01_site lin3f15_child lin3i03_meter lin3i05_law lin3i08_pass lin3r_rules lin3v04_pass lin3v09_site lin3v16_threes lin3v21_three.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e712_rest lin3e137_cnt lin3e220_choice lin3e223_token lin3e223_place lin3e368_origin lin3e36_res lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop lin3f01_enter lin3e699_guard lin3f01_site lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e705_end lin3f01_site lin3e136_foldv lin3e731_render lin3e699_guard lin3e712_rest lin3f15_child lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque previousGaps.
From L3 Require Import lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3i03_meter lin3e731_render lin3e136_foldv lin3f01_enter lin3f15_child lin3e220_choice lin3v04_pass lin3e93_sweep.
Local Open Scope nat_scope.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e221_loop lin3e223_place lin3e227_relay lin3e257_measured lin3e35_kap lin3e395_band lin3e456_mar lin3e504_hist lin3e56_memo lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e707_token lin3e712_rest lin3e714_train lin3e715_saved lin3e72_ind lin3e787_stop lin3e83_law lin3e91_chain lin3e93_sweep lin3f01_guard lin3f01_site lin3f27_link lin3h97_link lin3i03_front lin3i03_meter lin3i08_pass lin3i08_root lin3i18_cap lin3i47_metfront lin3r_rules lin3v04_band lin3v04_pass lin3v05_end lin3v05_step lin3v06_coarse lin3v08_exit lin3v08_fold lin3v08_size lin3v09_site lin3v14_cross lin3v14_face lin3v14_pinchs lin3v14_twin lin3v15_faceg lin3v15_last lin3v15_turn lin3v16_cthree lin3v16_four lin3v16_modes lin3v21_cthree lin3v21_four lin3w23_marker lin3w24_room lin3w26_lean lin3w48_c_w16_fold lin3w48_c_w20_pinch30 lin3w48_c_w23_pinch1 lin3w48_c_w24_fold lin3x05_last lin3x05_merge lin3x05_pass lin3x05_site lin3y03_num.
From L3 Require lin3xp0_stop lin3xn0_fold lin3xq9_fold lin3e36_res lin3f01_enter lin3ex4_pass lin3w48_c_w16_fold lin3xp0_site lin3xp0_read lin3v21_cthree lin3v15_turn lin3e715_saved.
From L3 Require lin3xt6_core lin3xt6_route lin3xt6_three lin3xp0_three lin3xp0_threes lin3xp0_read lin3xp0_stop lin3xq9_fold lin3xq9_stop lin3i47_metfront lin3v04_pass lin3i08_pass lin3e395_band lin3e456_mar lin3xn0_fold lin3v21_cthree.
From L3 Require Import lin3xt6_core lin3xt6_route lin3xt6_three.
Local Notation uT := lin3v08_fold.uT.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation lowD := lin3e257_measured.lowD.
Local Open Scope nat_scope.
Local Transparent upperP.
From L3 Require lin3xt4_ohead lin3xt6_reg lin3xt4_gap lin3xu5_head lin3xu5_route lin3f16_gates lin3f16_price lin3e105_skel lin3e709_walk lin3v16_modes lin3e83_law lin3e213_train lin3w48_c_w23_pinch1.
From L3 Require Import lin3e137_cnt lin3e35_kap lin3e93_sweep lin3xt6_reg lin3xt4_gap lin3xu5_head lin3xu5_route.
Local Open Scope nat_scope.
(* lin3xu5_reg: CROSSONE WITH A LEAN HEAD, THE READING ON PINCH AND FOLD TOGETHER (lin3xt6_reg.RegRoute: head digit 1, residue bound 8), BOTH turn parities.
   The pass ends KE 1 or KV 1, residue 3; on KV the first saved gap turns it (lin3i08_root.met_turn).  Either way the front behind the saved gaps is FE with size oneW + number of gaps. *)
Lemma one_facts n rear h a t g R : let k:=level n in let q:=lastTurn k in
 7<=k -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossOne -> (15*lin3e699_pin.measured k q<4*2^lin3e83_law.pK k)%Z ->
 tailData n q rear lin3e787_stop.CrossOne h a t g R ->
 h=18+4*q /\ a=trailIndex k h /\ t=3+2*(q+2) /\ R=trailRuns (previousGaps k q) rear /\
 (4<=turnsLeft (S n) (18+4*q) -> forall (RT:Route false n) Fb,rt_land RT Fb h a t g R (gapP RT (turnsLeft (S n) (18+4*q)) t) R).
Proof.
 intros k q K7 Stop Edge (Ea & s & mm & CD & TDm). cbv zeta in TDm. destruct TDm as (Hh & Ht & Hg & HR). fold k in Ea,CD.
 split;[exact Hh|]. split;[exact Ea|]. split;[exact Ht|]. split;[exact HR|]. intros U4 RT Fb.
 pose proof (lin3e700_space.room_to_cross n K7) as Room. fold k q in Room.
 pose proof (lin3f16_gates.previous_gates k q K7 eq_refl (proj1 Room)) as Gt.
 pose proof (lin3e787_stop.stop_exact k q K7 eq_refl) as Bad. rewrite Stop in Bad.
 cbv beta iota zeta delta [lin3e787_stop.stopSpec] in Bad.
 assert (Ej:lin3e227_relay.nextEight (20+8*q+8)=20+8*(q+2)) by (unfold lin3e227_relay.nextEight;lia).
 assert (Ed:lin3e227_relay.twoExtra (S (S (3+2*q)))=3+2*(q+2)) by (unfold lin3e227_relay.twoExtra;lia).
 pose proof (lin3xt4_ohead.lean_head_one n K7 Stop Edge) as Lh.
 pose proof (one_route false n RT q Fb s mm R (proj1 Room)) as T. cbv zeta in T.
 change (lin3h05_origin.indexO false q) with (20+8*q) in T. change (lin3h05_origin.countO false q) with (3+2*q) in T. rewrite Ej,Ed in T.
 change (lin3h05_origin.pairsO false q) with (18+4*q) in T.
 specialize (T ltac:(pose proof (lin3f01_site.last_room n K7) as Lr;fold k q in Lr;unfold lin3h05_origin.pairsO;cbn [lin3e368_origin.origin];lia) Gt CD Bad Lh U4).
 rewrite Ea,Hh,Ht,Hg. exact T.
Qed.
Theorem one_reading_reg n RT M rear (src:Q*tape) : RegRoute n RT M ->
 let m:=S n in let k:=level n in let q:=lastTurn k in let gs:=previousGaps k q in let w:=oneW RT (lin3v16_modes.uOne n) (3+2*(q+2)) in
 7<=k -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossOne -> (15*lin3e699_pin.measured k q<4*2^lin3e83_law.pK k)%Z ->
 4<=lin3v16_modes.uOne n -> gs<>[] -> w+length gs<=lin3e714_train.limit (upperP k) ->
 tailSite n q rear lin3e787_stop.CrossOne src ->
 exists dst,src -[tm]->+ dst /\ metAt (M (Fb1R m)) m (lin3h97_link.frontS 9 (upperP k) lin3f27_link.FE (w+length gs)) (den rear) dst.
Proof.
 cbv zeta. intros [Er Ex Ld] K7 Stop Edge U4 Ne Lim (h & a & t & g & R & TD & Pay & At).
 destruct (one_facts n rear h a t g R K7 Stop Edge TD) as (_ & _ & Ht & HR & L).
 specialize (L U4 RT (Fb1R (S n))). apply Ld in L. destruct (L src At) as (mid & Run & Met).
 fold (lin3v16_modes.uOne n) in Met. subst t R.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 pose proof (gapW_side false n RT (lin3v16_modes.uOne n) (3+2*(lastTurn (level n)+2)) Ex ltac:(lia)) as Gw.
 pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tg0.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (_ & Tg).
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim.
 set (w:=oneW RT (lin3v16_modes.uOne n) (3+2*(lastTurn (level n)+2))) in *.
 assert (PKb:422<=PK (level n)) by (unfold PK;lia).
 assert (Mu:4*(PK (level n)+3)<=lin3v16_modes.uOne n*(PK (level n)+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Q64:64<=w) by (unfold w,oneW;lia).
 unfold gapP in Met. rewrite Er,Ex,Gw in Met.
 destruct (lin3e709_walk.lastSide (rt_f RT) (lin3v16_modes.uOne n)).
 - destruct (previousGaps (level n) (lastTurn (level n))) as [|g0 gs'];[exfalso;exact (Ne eq_refl)|].
   inversion Tg as [|x xs Tg1 Tg2]. subst x xs. cbn [length] in *.
   destruct (lin3i08_root.met_turn (M (Fb1R (S n))) (S n) (w+1) g0 gs' rear mid P0 Tg1 ltac:(lia) ltac:(lia) Met) as (d1 & R1 & Pa1).
   destruct (lin3i08_root.met_gaps (M (Fb1R (S n))) (S n) (w+1) gs' rear d1 P0 Tg2 ltac:(lia) ltac:(lia) Pa1) as (d2 & R2 & Pa2).
   exists d2. split;[exact (progress_evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ R1 R2))|].
   replace (w+S (length gs')) with (w+1+length gs') by lia. exact Pa2.
 - rewrite Nat.add_0_r in Met.
   destruct (lin3i47_metfront.met_entered_any (M (Fb1R (S n))) (S n) false w 3 _ _ mid P0 Tg Q64 Lim (or_introl eq_refl) Met) as (dst & R1 & At1).
   exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
Qed.
(* the sizes: pinch qeOneP, fold qeOneF, the sizes of the old stop One *)
Lemma oneW_pinch n Ev Two : oneW (route_odd n Ev Two) (lin3v16_modes.uOne n) (3+2*(lastTurn (level n)+2))=lin3v16_modes.qeOneP n.
Proof.
 unfold oneW,route_odd,lin3v16_modes.qeOneP. cbn [rt_w].
 change (lin3h94_tail.tailSeedO false (S n)) with (lin3e705_end.tailSeed (S n)). unfold lin3e705_end.tailSeed. rewrite Ev,Two. lia.
Qed.
Lemma oneW_fold n Ev One : oneW (route_even false n Ev One) (lin3v16_modes.uOne n) (3+2*(lastTurn (level n)+2))=lin3v16_modes.qeOneF n.
Proof.
 unfold oneW,route_even,lin3v16_modes.qeOneF. cbn [rt_w]. unfold lin3h94_tail.tailSeedO. rewrite Ev,One. lia.
Qed.
