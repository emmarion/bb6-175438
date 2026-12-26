From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3d28_dd lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e223_place lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e92_crossz lin3e96_ind lin3e224_class lin3e787_stop lin3f01_tight lin3f01_trail lin3f01_enter lin3e699_guard lin3e699_pin lin3f01_site lin3e93_sweep.
From L3 Require Import lin3e478_moves lin3e331_unit lin3f01_tight lin3e707_train lin3e213_train lin3e216_room lin3e93_sweep lin3f10_stage lin3xs6_z_f10_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3e787_stop lin3e700_space lin3f10_guard lin3xs6_z_f10_guard lin3i05_pinch lin3i05_unit lin3xs6_z_i05_unit lin3i05_res lin3e758_meter lin3xs6_z_e758_meter lin3i03_meter lin3e714_reserve lin3xs6_z_e714_reserve lin3f14_child lin3xs6_z_f14_child lin3e731_render lin3e136_foldv lin3e51_wakef lin3v21_tight lin3v21_walk lin3xs6_z_v21_walk.
From L3 Require lin3h94_tail lin3h94_fold.
From L3 Require Import lin3xt6_core lin3ya3_z_xt6_core lin3xt6_route lin3ya3_z_xt6_route lin3ya8_z_xt6_route.
From L3 Require Import lin3e220_choice lin3e223_token lin3e91_chain lin3e712_rest lin3e699_guard lin3e787_stop.
From L3 Require lin3ya8_z_xu9_walk lin3xh4_ser lin3h05_origin lin3e787_stop lin3e227_relay lin3e707_token lin3xs6_z_e714_reserve lin3e709_walk lin3f11_walk.
From L3 Require Import lin3xu9_route.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex headFits measured.
Local Open Scope nat_scope.
Local Transparent lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Opaque previousGaps.
From L3 Require lin3ya5_price lin3ya5_lift lin3ya5_walk lin3ya5_site lin3x07_fser lin3f15_child lin3e51_wakef lin3v20_tail4 lin3e308_test.
From L3 Require lin3xs6_rel lin3xv3_num lin3xv8_fstep lin3xw6_chain lin3xw6_site lin3yb2_read lin3yb2_site lin3xv3_lwin lin3e17_val lin3i39_tail lin3e36_resK lin3e787_pair.
Import lin3h94_tail lin3h94_fold lin3h05_origin.
(* lin3yb2_route: THE LATE TRAIL WITH ITS GAP w AND ANY REAR, ONCE OVER lin3ya3_z_xt6_route.Route (new base): any origin, any route, any depth of the window lin3xw6_chain.nestW.
   lateRearT : the late object of the token T with the shorter train A, the gap w and the rear O.
   late_land : exit lateP: KV, digit rt_x, residue 3, size lateW.  It is the exit of the fourth merge's shorter child (lin3ya5_route.quadP): the same register.
   two_line, two_pair : lin3yb2_site's CrossTwo sites with the window as hypothesis.  No level cap. *)
Definition lateRearT k (T:Z) e0 es w (O:list lin3b2_rle.run) : list lin3b2_rle.run := let df:=lin3xv3_lwin.dfOf k T in
 lin3xv8_fstep.fallObjE k T (lin3xw6_chain.chainBs (PK k) (PK k-1) df (e0::es)) (lin3xw6_chain.chainLf (PK k-1) (e0::es)) (lin3xw6_chain.chainG (PK k) df (e0::es)) [] (lin3xw6_site.shortTrainN k (S (length es)) w O).
Definition lateW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t+PK (level n)+4-(tailSeedO o (S n)+1)-rt_x RT.
Definition lateP {o n} (RT:Route o n) u t (e:sst) := lin3xs6_z_e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) KV (rt_x RT) (lateW RT u t) 3 e.
Lemma phase_old r k x f q s : (r<=536870911)%Z -> phaseX r k x f q s -> lin3xt6_core.phaseX r k x f q s.
Proof. intros H P. destruct f;exact (proj1 (lin3xs6_rel.marginF_low r _ _ _ _ _ s ltac:(clear - H;lia)) P). Qed.
Theorem late_land o n (RT:Route o n) Fb h a t i j e0 es w Rr :
 let ka:=level n in let u:=turnsLeftO o (S n) h in let T:=tokJ ka i j in
 7<=ka -> 4<=a -> firstIndex o h=i0K ka+a -> 2*S h+4<=cntA (S n) o -> 2<=j -> expOK i j -> lin3xw6_chain.nestW ka e0 es T ->
 lin3xe0_trail.seriesL ka t (tailSeedO o (S n)+1) u (trlO ka (i0K ka+(a+2-2)) t (L6K ka) [] (finalPlanO o n (S h))) ->
 4<=u<=P0K ka -> t<=P0K ka -> lin3xv3_num.gapSizeR ka w ->
 rt_land RT Fb (S h) (a+2) t (L6K ka) (lateRearT ka T e0 es w Rr) (lateP RT u t) Rr.
Proof.
 intros ka u T K7 A4 Xa Hc J2 Ex Win Ser U4 T1 Gs.
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1 & Rc). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold ka in Sz.
 destruct (lin3xw6_chain.nestW_fall ka i j e0 es K7 J2 Ex Win) as (b0 & bs & EB & _ & FB & B0 & Rs & L1 & Lp1 & Lb & Gg & Gr & Mb). fold T in EB,FB,B0,Rs,L1,Lp1,Lb,Gg,Gr,Mb.
 apply (rt_open RT);[clear -A4;lia|unfold firstIndex in *;fold ka;clear -Xa;lia|exact Hc|]. fold ka. intros d0 D0.
 destruct (lin3yb2_read.fall_rear (length es) (rt_x RT) (rt_r RT) ka (rt_f RT) (rt_w RT) t (tailSeedO o (S n)+1) u _ T b0 bs _ _ w Rr d0
   X1 Xf ltac:(unfold rOK,lin3f10_guard.rOK in *;clear -R0 Rc;lia) ltac:(unfold rOK,lin3f10_guard.rOK in *;clear -R0 Rc;lia) K7 ltac:(clear -Tag;lia) Ser U4 T1 Sz FB B0 Rs L1 Lp1 Lb Mb Gg Gr Gs (phase_old _ _ _ _ _ _ Rc D0)) as (qx & obj & len & e & St & Qx & _ & _ & Mg & Eq).
 exists obj,len,e. split;[exact St|]. split.
 - unfold lateP. apply (proj2 (lin3xs6_rel.marginF_low (rt_r RT+1) _ _ _ _ _ e ltac:(clear -Rc;lia))). fold ka. unfold lateW. fold ka.
   replace (rt_w RT+u*(PK ka+3)+t+PK ka+4-(tailSeedO o (S n)+1)-rt_x RT) with qx by (clear -Qx;lia). exact Mg.
 - unfold lateRearT. cbv zeta. rewrite EB. exact Eq.
Qed.
Lemma win_head k i j e0 es : 7<=k -> 2<=j -> lin3xw6_chain.nestW k e0 es (tokJ k i j) -> let df:=lin3xv3_lwin.dfOf k (tokJ k i j) in
 S (length es)<=PK k /\ (expOK i j -> lin3xw6_chain.headOK k (tokJ k i j) (firstn (S (length es)) (lin3e17_val.dtsN (PK k))) (lin3xw6_chain.chainBs (PK k) (PK k-1) df (e0::es)) (lin3xw6_chain.chainLf (PK k-1) (e0::es)) (lin3xw6_chain.chainG (PK k) df (e0::es))).
Proof.
 intros K J Win df. split.
 - pose proof (lin3xw6_chain.chain_len k (e0::es) (PK k) (PK k-1) df Win ltac:(discriminate)) as Cl. cbn [length] in Cl. clear -Cl. lia.
 - intro Ex. destruct (lin3xw6_chain.nestW_fall k i j e0 es K J Ex Win) as (b0 & bs & Eb & Fo). fold df in Eb,Fo. rewrite Eb. exact (proj1 Fo).
Qed.
Local Notation prepared o n Q := (first_dateO o (level n)<=Q /\ 2*pairsO o (S Q)<=cntA (S n) o /\ 2*pairsO o Q+12<=cntA (S n) o /\ lin3e36_resK.fitsK (level n) (pairBase (level n) o (pairsO o Q)+10)).
Theorem two_line o n Fb Q (Rr:list run) e0 es c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=lin3e227_relay.nextEight (indexO o Q+8) in let d:=lin3e227_relay.twoExtra (S (S (countO o Q))) in
 let h:=S k in let a:=trailIndexO ka o h in let t:=S d in let T:=tokJ ka (j+2) (t+2) in
 7<=ka -> prepared o n Q -> stopSpec ka j d CrossTwo -> (60*Yq ka (j+2) (2+t)<13*2^pK ka)%Z -> lin3xw6_chain.nestW ka e0 es T ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists dst w,c -[tm]->+ dst /\ lin3xv3_num.gapSizeR ka w /\
  tailAtO o n (Lres (S n) Fb) (S h) (a+2) t (L6K ka) (lateRearT ka T e0 es w Rr) dst /\
  lin3xe0_trail.seriesL ka t (tailSeedO o (S n)+1) (turnsLeftO o (S n) h) (trlO ka (i0K ka+(a+2-2)) t (L6K ka) [] (finalPlanO o n (S h))) /\
  4<=a /\ firstIndex o h=i0K ka+a /\ 2*S h+4<=cntA (S n) o /\ expOK (j+2) (t+2).
Proof.
 intros ka k j d h a t T K7 Pr Test Lo Win Bs. destruct (win_head ka (j+2) (t+2) e0 es K7 ltac:(clear;lia) Win) as (Mb & Wf).
 destruct (lin3yb2_site.two_fall_line o (length es) _ _ _ n Fb Q Rr c K7 Pr Test Lo Mb Wf Bs) as (dst & w & Run & Gs & At & _ & Q0).
 exists dst,w. exact (conj Run (conj Gs (conj At Q0))).
Qed.
Theorem two_pair n q rear e0 es c :
 let ka:=level n in let j:=20+8*(q+2) in let d:=3+2*(q+2) in
 let h:=19+4*q in let a:=trailIndexO ka false h in let t:=S d in let T:=tokJ ka (j+2) (t+2) in
 7<=ka -> q=lastTurn ka -> stopSpec ka j d CrossTwo -> (60*Yq ka (j+2) (2+t)<13*2^pK ka)%Z -> lin3xw6_chain.nestW ka e0 es T ->
 lin3e787_pair.pairSite n q rear CrossTwo c ->
 exists dst w,c -[tm]->* dst /\ lin3xv3_num.gapSizeR ka w /\
  tailAtO false n (Lres (S n) (Fb1R (S n))) (S h) (a+2) t (L6K ka) (lateRearT ka T e0 es w (trailRuns (previousGaps ka q) rear)) dst /\
  lin3xe0_trail.seriesL ka t (tailSeedO false (S n)+1) (turnsLeftO false (S n) h) (trlO ka (i0K ka+(a+2-2)) t (L6K ka) [] (finalPlanO false n (S h))) /\
  4<=a /\ firstIndex false h=i0K ka+a /\ 2*S h+4<=cntA (S n) false /\ expOK (j+2) (t+2).
Proof.
 intros ka j d h a t T K7 Eq Test Lo Win Bs. destruct (win_head ka (j+2) (t+2) e0 es K7 ltac:(clear;lia) Win) as (Mb & Wf).
 destruct (lin3yb2_site.two_fall_pair (length es) _ _ _ n q rear c K7 Eq Test Lo Mb Wf Bs) as (dst & w & Run & Gs & At & _ & Q0).
 exists dst,w. exact (conj Run (conj Gs (conj At Q0))).
Qed.
