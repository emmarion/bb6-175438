(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d18_to_d26_hand e111_conv_to_int e21_to_e196_balance e126_to_e402_gate b2_to_s3_walk d0_to_e18_cycle d25_to_s5_absorb
 e101_to_i18_meter e112_to_e216_room e122_to_i44_rear e134_to_i06_rear e17_to_e54_endl e20_to_xh4_ser e221_to_e308_gate e227_to_e373_lift
 e331_to_e709_stage e37_to_e127_toti e450_to_xw2_fold e478_to_e478_gen e708_to_v21_tight e724_to_xv5_poly e74_to_e96_ind e84_to_e734_frozen
 e556_to_i44_tape e478_to_e478_gen.
From L3 Require lin3e105_skel lin3e108_l1s lin3e35_kap lin3e705_end lin3e707_cost lin3e93_sweep lin3e94_trunc lin3h94_tail lin3r_rules.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.


Module lin3xs8_wcore.
(* This file speaks of the register only; no route or level enters.  The register's pass over a trail whose last gap is a wide one (lin3f11_walk.seriesW: the lifted and the full the merge of the second half stop), and that gap itself,
   for both head digits x (1 pinch, fold, line; 0 child). *)
Import lin3b2_rle lin3e108_l1s lin3e35_kap lin3e709_walk lin3e707_token lin3e20_zone lin3e714_reserve lin3i03_meter lin3e331_unit lin3e105_skel
 lin3f11_walk lin3e51_wakef lin3e216_room lin3e223_place lin3e734_hold lin3e93_sweep lin3xt6_core.
(* Finish the wide gap either here or after further markers leading
   into the short word. Only the first marker can leave a high residue. *)
Lemma wide_finish r k x f w0 t u n v os d0 extra gs g :
 x<=1 -> (1<=r<=536870911)%Z -> 3<=k ->
 seriesW k v n t u os -> 4<=u<=P0K k -> n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 v::extra=gs++[g] -> length gs<=2*PK k+3 -> Forall (broad k) gs ->
 (p4 (P0K k)<=Z.of_N g<=64*p4 (upperP k))%Z -> frontAt x r (p4 (PK k)) (facing f) w0 2 d0 ->
 let b:=lastSide f u in
 exists c obj len e,StepM d0 obj len e /\ (c=rN g \/ gs=[] /\ b=true /\ c=4+rN g mod 2) /\
  frontAt x (r+1) (p4 (upperP k)) (facing (negb b)) (w0+u*(PK k+3)+n-t+length gs) c e /\
  (forall T,den (runsL k os (trailRuns extra T)) 0inf=obj (den T 0inf)).
Proof.
 intros X (R & Rc) K Ser U N T8 W0 Extra Len Tags G D0 b.
 destruct (lin3h96_series.scales k u K U) as ((Big & B1 & B2) & PKe & UPe & Mu & Mu4 & Sq & Mv & Cl).
 destruct (wide_walkX r k v n t u os x X R K Ser f w0 d0 ltac:(lia) D0)
   as (d & w & xs & obj & len & Step & Lv & Wl & Bx & I & Eq). fold b in Lv.
 pose proof (lag_le (past b) x) as Lg.
 pose proof (compare_p4 (PK k) (upperP k) ltac:(lia)) as Up.
 destruct (read_markers (r+1) k x b w (xs++gs) g (p4 (upperP k)) d X ltac:(lia) K
   ltac:(rewrite length_app;lia) ltac:(apply Forall_app;auto) Up G) as (e & V & M).
 { apply (lift_reserve r (p4 (PK k)));[lia|lia|lia|exact Lv]. }
 exists (lin3f12_gap.resM b (xs++gs) g). do 2 eexists. exists e.
 split;[exact (StepM_trans _ _ _ _ _ _ _ Step V)|]. split.
 - unfold lin3f12_gap.resM. destruct b;[destruct xs,gs|];auto.
 - rewrite length_app in M. replace (w+(length xs+length gs)+1) with (w0+u*(PK k+3)+n-t+length gs) in M by lia.
   split;[exact M|]. intro T.
   rewrite (Eq (trailRuns extra T)),trailRuns_den,<-trailR_app,<-app_assoc.
   cbn [app]. rewrite Extra,app_assoc,markers. reflexivity.
Qed.
(* The whole pass. The parity of the turns gives the front behind it. *)
Theorem wide_readX r k x f w0 t u n g os d0 :
 x<=1 -> (1<=r<=536870911)%Z -> 3<=k -> seriesW k g n t u os -> 4<=u<=P0K k -> n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 (p4 (P0K k)<=Z.of_N g<=64*p4 (upperP k))%Z -> frontAt x r (p4 (PK k)) (facing f) w0 2 d0 ->
 let b:=lastSide f u in
 exists c obj len e,StepM d0 obj len e /\ (c=lin3e105_skel.rN g \/ b=true /\ c=4+lin3e105_skel.rN g mod 2) /\
  frontAt x (r+1) (p4 (upperP k)) (facing (negb b)) (w0+u*(PK k+3)+n-t) c e /\
  (forall R,den (runsL k os R) 0inf=obj (den R 0inf)).
Proof.
 intros X R K Ser U N T8 W0 G D0 b.
 destruct (wide_finish r k x f w0 t u n g os d0 [] [] g X R K Ser U N T8 W0
   eq_refl (Nat.le_0_l _) (Forall_nil _) G D0) as (c & o & l & e & Run & C & M & D).
 fold b in C,M. cbn [length] in M. rewrite Nat.add_0_r in M.
 exists c,o,l,e. split;[exact Run|]. split;[tauto|exact (conj M D)].
Qed.
(* The first word of a trail keeps its wide gap, or it is lean or fallen and
   ends in a head whose word is closed. Two facts give the front behind the
   trail: that choice, and the parity of the turns. *)
Definition firstWord k g n t u extra (path:list run->list run) (closed:bool) :=
 if closed then headed k g n t u extra path else extra=0 /\ exists os,seriesW k g n t u os /\ path=runsL k os.
Theorem trail_front r k x f w0 n t u extra path g closed d0 :
 x<=1 -> (1<=r<=536870911)%Z -> 3<=k -> 4<=u<=P0K k -> n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 -> extra<=PK k ->
 (p4 (P0K k)<=Z.of_N g<=64*p4 (upperP k))%Z -> firstWord k g n t u extra path closed -> frontAt x r (p4 (PK k)) (facing f) w0 2 d0 ->
 let fr:=if closed then past (lastSide f u) else facing (negb (lastSide f u)) in
 exists c obj len e,StepM d0 obj len e /\ frontAt x (r+1) (p4 (upperP k)) fr (w0+u*(PK k+3)+n+extra-t) c e /\
  (c=rN g \/ fr=F1 /\ c=4+rN g mod 2) /\ (forall R,den (path R) 0inf=obj (den R 0inf)).
Proof.
 intros X R K U N T W0 Ex G Gap D0 fr. destruct closed;cbn [firstWord] in Gap.
 - destruct (head_close r k x f w0 t u n g extra path d0 X R K Gap U N Ex T W0 G D0) as (obj & len & w & e & Step & M & W & Eq).
   replace w with (w0+u*(PK k+3)+n+extra-t) in M by lia. exists (rN g),obj,len,e. exact (conj Step (conj M (conj (or_introl eq_refl) Eq))).
 - destruct Gap as (-> & os & Ser & ->).
   destruct (wide_readX r k x f w0 t u n g os d0 X R K Ser U N T W0 G D0) as (c & obj & len & e & Step & C & M & Eq).
   rewrite Nat.add_0_r. exists c,obj,len,e. split;[exact Step|]. split;[exact M|]. split;[|exact Eq].
   unfold fr. destruct C as [C|[-> C]];[left;exact C|right;exact (conj eq_refl C)].
Qed.
(* The older word behind a low pass takes the register from any front to
   F1 or FV, two turns of PK+3 cells further, or one cell less. *)
Import lin3e131_frzt1 lin3v23_word.
Lemma older_front r k x w fr c s g : let p:=2*PK k+3 in
 x<=1 -> (1<=r)%Z -> 3<=k -> w+p+3<=lin3e707_train.ceiling k ->
 charge p p (bneed p) g -> (p4 (upperP k)<=Z.of_N (g-bneed p)<=64*p4 (upperP k))%Z ->
 c=3 \/ fr=F1 /\ c=5 -> frontAt x r (p4 (upperP k)) fr w c s ->
 exists e,BRead s (PK k) g e /\ frontAt x r (p4 (upperP k)) (behindWord fr) (w+wordGrowth fr c (PK k)) (rN (g-bneed p)) e.
Proof.
 intros p X R K C Bc G Rc M. pose proof (proj1 (large_scale k K)) as Big. pose proof (ceiling_limit k) as L.
 pose proof (compare_p4 p (upperP k) ltac:(unfold p,upperP,Pnx;lia)) as Up. pose proof (lag_le fr x) as Lg.
 assert (Pay:paid (rowOf fr c) (PK k) g (rN (g-bneed p))).
 { replace (rowOf fr c) with (match fr with FE=>FromE | F1=>FromOdd | FV=>FromV3 end) by (destruct Rc as [->|[-> ->]];[destruct fr|];reflexivity).
   destruct fr;refine (conj Bc (conj (conj _ (proj2 G)) eq_refl));exact (Z.le_trans _ _ _ Up (proj1 G)). }
 exact (older_word fr x r r (PK k) (upperP k) w c s g _ X R R ltac:(unfold PK;lia) ltac:(unfold upperP,Pnx;lia) ltac:(lia) ltac:(tauto) Pay (fun _ _ _ _ _ H=>H) M).
Qed.
End lin3xs8_wcore.

Module lin3zg_pinch.
(* the sweep and the first units behind a met pinch, for any tail series *)
Import lin3e126_read lin3r_rules lin3b2_rle lin3e37_lean lin3e35_kap lin3e96_ind lin3e331_unit lin3e93_sweep lin3e707_token lin3e705_end lin3h94_tail
 lin3i05_unit lin3e758_meter lin3i03_meter lin3e368_origin lin3e108_l1s lin3f27_link lin3e111_marg lin3e140_dth lin3k_phi lin3d28_dd lin3e707_cost.
(* the last pair, the new register, the dead word, the first unit and the marks *)
Theorem pinch_start m os R src :
 let k:=S m+2 in
 Nat.even m=false -> leftCountO false m=2 ->
 tailAt false m (Lres m) os R src ->
 exists dst,src -[tm]->+ dst /\
  metS m (frontAt 1 lin3xs6_rel.entry (p4 (PK k)) FE (2*PK k+P0K k+15) 2) (den (runsL k os R)) dst.
Proof.
 intros k Ew Two Start. unfold tailAt in Start. change (S m+2) with k in Start.
 assert (O:Nat.odd m=true) by (unfold Nat.odd;rewrite Ew;reflexivity).
 assert (K:3<=k) by (unfold k;lia).
 destruct (large_scale k K) as (Big & Y0 & Y1). assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256) by (unfold lin3e707_train.ceiling;rewrite Nat.pow_2_r;lia).
 assert (Ea:trailEnd false m=listEnd k-1).
 { pose proof (list_count false m) as Z. change (S m+2) with k in Z. unfold trailEnd. rewrite Two. lia. }
 rewrite Ea,(lin3e451_pairs.left_end k _ 2) in Start by (pose proof (lin3e78_old.list_long k K);lia). pose proof (proj1 (lin3e94_trunc.TrS_exp k K _ _ _ _ _ _ Start)) as N5. unfold tailSeedO in Start. rewrite Ew,Two in Start. change (2*2-1+1) with 4 in Start.
 destruct (last_crossing m Ew) as (Z & Gb).
 change (S m+2) with k in Z,Gb.
 destruct (lin3e455_front.zero_to_start m 4 (L6K k) (runsL k os R) src O) as (gz & h & I & W0 & G0 & n0 & Gz & Dead & Mid & Rp0 & Span & Run0);
   [exact Z|exact Start|].
 change (S m+2) with k in Gz,Run0. replace (listEnd k-1-2) with (listEnd k-3) in Run0 by lia.
 destruct (Gb gz Gz) as (Gb1 & Gb2). destruct (dead_broad m h Dead) as ((Db1 & Db2) & Dr).
 destruct (pair_cap m Ew) as (X5 & T5). change (S m+2) with k in X5,T5,Db1,Db2. set (i:=listEnd k-3) in *.
 destruct (pinch_sizes m) as (_ & Qs). change (S m+2) with k in Qs.
 assert (Top:3*PK k+20<=lin3e707_train.ceiling k) by (clear - PKe Cl;lia). clear Cl.
 assert (Cost:forall q,q<=3*PK k+20 -> (BQ q<=p4 (P0K k))%Z) by (intros q Q;apply small_cost;[clear - Big;lia|exact (Nat.le_trans _ _ _ Q Top)]).
 assert (P0:128<=PK k /\ (256<=p4 (PK k))%Z) by (clear - Big PKe Y0 Y1;lia). destruct P0 as (P128 & P256).
 destruct (last_gap k K) as ((Lo6 & Hi6) & R6).
 pose proof (Cost (PK k+3) ltac:(clear;lia)) as C1. pose proof (Cost (PK k+3+qS m) ltac:(clear - Qs PKe;lia)) as C2.
 pose proof (Cost (3+(PK k+3+qS m)) ltac:(clear - Qs PKe;lia)) as C3. pose proof (Cost (3+(PK k+3+qS m)+PK k) ltac:(clear - Qs PKe Big;lia)) as C4.
 (* the dead word, the first marker of the unit, its train and the marks *)
 destruct (lin3e366_drop.train_step lin3xs6_rel.entry (PK k) K1 1 (PK k+3) _ _ (qS m) Short h KV 1 (3+(PK k+3+qS m)) (lin3e105_skel.rN (N.of_nat h)) ltac:(discriminate) P256 ltac:(discriminate) ltac:(clear - Qs PKe;lia)
   ltac:(rewrite Qs,(Nat.add_comm _ 2);cbn [Nat.add];rewrite !lin3e93_sweep.fourS;clear - C1 Y0;lia)
   (restart_margin m I Mid) ltac:(clear - C2 Db1 Db2;lia) eq_refl) as (d0 & E0 & D0 & _).
 rewrite Dr in D0. set (q0:=3+(PK k+3+qS m)) in *.
 destruct (lin3e714_step.unwrap_r lin3xs6_rel.entry (p4 (PK k)) 1 q0 d0 (L6K k) ltac:(discriminate) P256 D0 ltac:(clear - C3 Lo6;lia) Hi6) as (d1 & E1 & D1).
 rewrite R6 in D1. change (lin3e714_reserve.margin lin3xs6_rel.entry (p4 (PK k)) K1 0 q0 4 d1) in D1.
 destruct (lin3e366_drop.train_step lin3xs6_rel.entry (PK k) K1 0 q0 4 d1 (PK k) Long gz KE 1 (2+(q0+PK k)) (lin3e105_skel.rN (N.of_nat gz)) ltac:(discriminate) P256 ltac:(discriminate) ltac:(clear - P128;lia)
   ltac:(clear - C3 Y0 Y1;lia) D1 ltac:(clear - C4 Gb1 Gb2;lia) eq_refl) as (d2 & E2 & D2 & _).
 destruct (lin3h94_lead.closing_train lin3xs6_rel.entry k i 4 2 4 KE 1 (2+(q0+PK k)) _ d2 ltac:(discriminate) K
   ltac:(discriminate) ltac:(clear;lia) ltac:(clear;lia) X5 T5 ltac:(clear - Top Qs PKe Big q0;lia) D2) as (d3 & E3 & D3).
 replace (2+(q0+PK k)+4+1) with (2*PK k+P0K k+15) in D3 by (clear - Qs q0;lia).
 pose proof (meter_start _ _ _ _ _ Rp0 Span) as Mt.
 destruct (met_run _ m _ _ _ _ _ _ _ (den (runsL k os R) 0inf)
   (StepM_trans _ _ _ _ _ _ _ E0 (StepM_trans _ _ _ _ _ _ _ (StepM_trans _ _ _ _ _ _ _ E1 E2) E3)) Rp0 Mt) as (W' & G' & t' & Rp' & X & Mt').
 cbv beta in X. rewrite <-!markers in X.
 replace (N.to_nat (L6K k)) with (6*Lp (PK k)) in X by (rewrite lin3b1_jump.LpN_eq;clear;lia).
 eexists. split;[exact (progress_evstep_trans _ _ _ _ Run0 X)|].
 exists d3,W',G',t'. exact (conj D3 (conj Rp' (conj eq_refl Mt'))).
Qed.
End lin3zg_pinch.

Module lin3i03_fold.
Import lin3e37_lean lin3e108_l1s lin3e368_origin lin3e451_pairs lin3e96_ind lin3h94_tail.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* With a single pair left, the child, the fold and the line arrive at the
   same indexed tail (wake_join, EB_join). Only the subsequent machine step uses parity. *)
Lemma single_tail o m os R c :
 let k:=S m+2 in leftCountO o m=1 -> tailAt o m (Lres m) os R c ->
 lin3e94_trunc.TrS k (lin3e35_kap.listEnd k) (tailSeedO o m+1) (L6K k) (runsL k os R) (leftFrom k (lin3e35_kap.listEnd k) (Lres m)) c.
Proof.
 intros k One Start.
 assert (Z:trailEnd o m=lin3e35_kap.listEnd k).
 { pose proof (list_count o m) as H. change (S m+2) with k in H. unfold trailEnd. rewrite One. lia. }
 unfold tailAt in Start. change (S m+2) with k in Start. rewrite Z in Start. exact Start.
Qed.
End lin3i03_fold.

Module lin3x07_ffold.
(* The two folds open in the same way for any suffix of the trail. *)
Import lin3r_rules lin3b2_rle lin3e35_kap lin3e96_ind lin3i03_meter lin3e93_sweep lin3h94_tail lin3f27_link.
Theorem fold_start o m : let k:=S m+2 in Nat.even m=true -> lin3e705_end.leftCountO o m=1 -> forall os R src,
  tailAt o m (Lres m) os R src ->
  exists dst,src -[tm]->+ dst /\ metS m (frontAt 1 lin3xs6_rel.entry (p4 (PK k)) F1 (PK k+7) 2) (den (lin3e108_l1s.runsL k os R)) dst.
Proof.
 intros k Ew One os R src Start.
 destruct (lin3e112_join.wake_join m _ _ _ src (lin3i03_fold.single_tail o m os R src One Start)) as (U & t & G & Rp & _ & Count & Wake).
 replace (lin3e705_end.tailSeedO o m+1) with 3 in Wake by (unfold lin3e705_end.tailSeedO;rewrite Ew,One;reflexivity).
 destruct (lin3h94_lead.lead_pass m Ew) as (d & Read & Front).
 assert (Mt:lin3e758_meter.meter (lin3i18_meter.startCap m) (lin3e130_ind.sEA m) U G t).
 { apply lin3e758_meter.meter_start;[exact Rp|]. unfold lin3e757_bound.span. pose proof (lin3e395_band.wake_cap m). lia. }
 destruct (met_run _ m _ _ _ _ _ _ _ (den (lin3e108_l1s.runsL k os R) 0inf) Read Rp Mt) as (W' & G' & u & Rp' & Go & Mt').
 eexists. split;[exact (progress_evstep_trans _ _ _ _ Wake Go)|]. exists d,W',G',u. exact (conj Front (conj Rp' (conj eq_refl Mt'))).
Qed.
End lin3x07_ffold.

Module lin3xv3_num.
(* the numbers of a cascade with a small gap behind the train.
   gapSizeR   : 256 X^2 .. 40 p4 (upperP) cells, 3 mod 4 (`produced`, the word of the second half, lin3f14_gap.cycle_band; the big gap of the other stops too);
   dropsRearG : the markers vs, a gap g (0 mod 4) and the frozen word WOv(p+1), p = 2PK+2-length vs, priced by any Price. *)
Import lin3b2_rle lin3e35_kap lin3e223_place lin3e93_sweep lin3xt6_core.
Local Notation rN := lin3e105_skel.rN.
Definition gapSizeR ka w := (256*(p4 (PK ka)*p4 (PK ka))<=Z.of_nat w<=40*p4 (upperP ka) /\ Z.of_nat w mod 4=3)%Z.
Definition dropsRearG (Price:nat->nat->Prop) ka (vs:list N) (g:N) p rest (R Rr:list run) :=
 p+length vs=2*PK ka+2 /\ P0K ka+1<=p /\ Forall (lin3e707_token.broad ka) vs /\ (p4 (P0K ka)<=Z.of_N g<=64*p4 (upperP ka))%Z /\ rN g=0 /\
 den R 0inf=lin3m2_ahalf.WOv (S p) *> [S0]^^rest *> den Rr 0inf /\ Price p rest.
End lin3xv3_num.
