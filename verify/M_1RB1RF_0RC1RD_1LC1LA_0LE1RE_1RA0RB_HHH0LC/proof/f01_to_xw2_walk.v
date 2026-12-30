(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c6_to_z09_h2 d0_to_e18_cycle d25_to_s5_absorb e0_to_e0_fastphi e101_to_i18_meter e111_conv_to_int e112_to_e216_room
 e122_to_i44_rear e126_to_e402_gate e131_to_f79_base e134_to_i06_rear e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e206_to_e482_bill e206_to_e618_low
 e20_to_xh4_ser e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e227_to_e373_lift e270_to_e615_leaf e331_to_e709_stage e35_to_e702_origin
 e37_to_e127_toti e445_to_i49_final e450_to_xw2_fold e453_to_e453_pinch e456_to_i05_res e478_to_e478_gen e478_to_f03_fits e494_to_h10_route e556_to_i44_tape
 e708_to_v21_tight e724_to_xv5_poly e74_to_e96_ind e78_to_e89_e83 e83_to_e105_model e84_to_e734_frozen e89_to_e701_range f01_to_f03_head f10_to_f10_stage
 v07_to_xw2_touch.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3i39_rows.
Import Individual62 lin3f27_link.
Definition entryFront (b:bool) := if b then F1 else FE.
End lin3i39_rows.

Module lin3xs8_wcore.
(* This file speaks of the register only; no route or level enters.  The register's pass over a trail whose last gap is a wide one (lin3f11_walk.seriesW: the lifted and the full MergeFour stop), and that gap itself,
   for both head digits x (1 pinch, fold, line; 0 child). *)
Import lin3b2_rle lin3e108_l1s lin3e35_kap lin3e707_train lin3e709_walk lin3e707_token lin3e707_cost lin3e20_zone lin3e714_reserve lin3f10_guard lin3i03_meter
 lin3e331_unit lin3e105_skel lin3f11_walk lin3e51_wakef lin3e213_train lin3e216_room lin3e223_place lin3e734_hold lin3e17_law lin3e714_train
 lin3e93_sweep lin3xt6_core.
Definition entryX r Y (x:nat) (b:bool) q c := if b then lin3e714_reserve.margin r Y K1 (1-x) q c else lin3e714_reserve.margin r Y KE x q c.
(* Finish the wide gap either here or after further markers leading
   into the short word. Only the first marker can leave a high residue. *)
Lemma wide_finish r k x f w0 t u n v os d0 extra gs g :
 x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) -> 3<=k ->
 seriesW k v n t u os -> 4<=u<=P0K k -> n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 v::extra=gs++[g] -> length gs<=2*PK k+3 -> Forall (broad k) gs ->
 (p4 (P0K k)<=Z.of_N g<=64*p4 (upperP k))%Z -> phaseX r k x f w0 d0 ->
 let b:=lastSide f u in
 exists c obj len e,StepM d0 obj len e /\ (c=rN g \/ gs=[] /\ b=true /\ c=4+rN g mod 2) /\
  phaseQ (r+1) (p4 (upperP k)) x (negb b) (w0+u*(PK k+3)+n-t+length gs) c e /\
  (forall T,den (runsL k os (trailRuns extra T)) 0inf=obj (den T 0inf)).
Proof.
 intros X Xf R (R1 & Rc) K Ser U N T8 W0 Extra Len Tags G D0 b.
 destruct (lin3h96_series.scales k u K U) as ((Big & B1 & B2) & PKe & UPe & Mu & Mu4 & Sq & Mv & Cl).
 destruct (wide_walkX r k v n t u os x X R K Ser f w0 d0 Xf (proj1 W0) ltac:(lia) D0)
   as (d & w & xs & obj & len & Step & Lv & Wl & Bx & I & Eq). fold b in Lv.
 destruct (phase_bounds x b w X) as (_ & End).
 pose proof (compare_p4 (PK k) (upperP k) ltac:(lia)) as Up.
 destruct (read_markers (r+1) k x b w (xs++gs) g (p4 (upperP k)) d X R1 K
   ltac:(lia) ltac:(rewrite length_app;lia) ltac:(apply Forall_app;auto) Up G) as (e & V & M).
 { apply (lift_reserve r (p4 (PK k)));[exact (proj1 R)|lia|lia|apply lin3xs6_rel.liftR_ok;lia|exact Lv]. }
 exists (lin3f12_gap.resM b (xs++gs) g). do 2 eexists. exists e.
 split;[exact (StepM_trans _ _ _ _ _ _ _ Step (trainM_ok _ _ _ V))|]. split.
 - unfold lin3f12_gap.resM. destruct b;[destruct xs,gs|];auto.
 - rewrite length_app in M. replace (w+ (length xs+length gs)+3) with (w0+u*(PK k+3)+n-t+length gs) in M by lia.
   split;[exact M|]. intro T.
   rewrite (Eq (trailRuns extra T)),trailRuns_den,<-trailR_app,<-app_assoc.
   cbn [app]. rewrite Extra,app_assoc,markers. reflexivity.
Qed.
(* the whole pass: any side the register starts on, any head digit; it leaves on side b = the parity of the turns, wide gap read *)
Theorem wide_readX r k x f w0 t u n g os d0 :
 x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) -> 3<=k -> seriesW k g n t u os -> 4<=u<=P0K k -> n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 (p4 (P0K k)<=Z.of_N g<=64*p4 (upperP k))%Z -> phaseX r k x f w0 d0 ->
 let b:=lastSide f u in
 exists c obj len e,StepM d0 obj len e /\ (c=lin3e105_skel.rN g \/ b=true /\ c=4+lin3e105_skel.rN g mod 2) /\
  entryX (r+1) (p4 (upperP k)) x b (w0+u*(PK k+3)+n-t+(if b then 0 else 1-x)) c e /\
  (forall R,den (runsL k os R) 0inf=obj (den R 0inf)).
Proof.
 intros X Xf R R1 K Ser U N T8 W0 G D0 b.
 destruct (wide_finish r k x f w0 t u n g os d0 [] [] g X Xf R R1 K Ser U N T8 W0
   eq_refl (Nat.le_0_l _) (Forall_nil _) G D0) as (c & o & l & e & Run & C & M & D).
 fold b in C,M. cbn [length] in M. rewrite Nat.add_0_r in M.
 exists c,o,l,e. split;[exact Run|]. split;[tauto|]. split;[destruct b;exact M|exact D].
Qed.
(* the wide gap and the older word behind it: the state on side b *)
Definition olderX r Y (x:nat) (b:bool) q c := if b then lin3e714_reserve.margin r Y KV x q c else lin3e714_reserve.margin r Y K1 (1-x) q c.
(* The older word approached on K1.  Its initial digit is 1-x;
   the first place of the word adds precisely that digit. *)
Lemma older_K r k x q c s g : let p:=2*PK k+3 in
 x<=1 -> rOK r -> 3<=k -> 64<=q -> q+p+1<=lin3e707_train.ceiling k ->
 bchk p g=true -> (p4 (upperP k)<=Z.of_N (g-bneed p)<=64*p4 (upperP k))%Z ->
 c=3 \/ c=5 -> margin r (p4 (upperP k)) K1 (1-x) q c s ->
 exists a,BRead s (PK k) g a /\
  margin r (p4 (upperP k)) KV x (q+p+3+(1-x)) (rN (g-bneed p)) a.
Proof.
 intros p X R K Q C Bc G Cc M. destruct (large_scale k K) as (Big & B1 & B2).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 pose proof (LpN_Z p) as Lz. rewrite <-p4_eq,fourS in Lz.
 pose proof (compare_p4 (P0K k) p ltac:(lia)) as Cp. pose proof (compare_p4 p (upperP k) ltac:(lia)) as Cu.
 unfold lin3e707_train.ceiling in C.
 pose proof (small_cost (P0K k) q ltac:(lia) ltac:(lia)) as V0.
 pose proof (small_cost (P0K k) (q+(1-x)+p) ltac:(lia) ltac:(lia)) as V1.
 assert (Lm:q+(1-x)+p<=limit (upperP k)) by (unfold limit;rewrite Nat.pow_2_r in C |- *;rewrite UPe,PKe;nia).
 destruct (lin3v04_frozen.frozen_K r (upperP k) (PK k) (1-x) q c s g ltac:(lia) R ltac:(lia) ltac:(fold p;lia)
   Q Lm ltac:(fold p;lia) ltac:(fold p;lia) Bc ltac:(fold p;lia) ltac:(auto) M) as (a & E & A).
 exists a. split;[exact E|]. fold p in A. replace (1-(1-x)) with x in A by lia.
 replace (q+p+3+(1-x)) with (q+(1-x)+p+3) by lia. exact A.
Qed.
Theorem wide_olderX r k x f w0 t u n g cr os d0 : let p:=2*PK k+3 in
 x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) -> 3<=k -> lin3f11_walk.seriesW k g n t u os -> 4<=u<=P0K k -> n<=P0K k -> t<=8 ->
   64<=w0<=3*PK k+20 ->
 (p4 (P0K k)<=Z.of_N g<=64*p4 (upperP k))%Z -> lin3e105_skel.rN g=3 -> bchk p cr=true -> (p4 (upperP k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k))%Z ->
 phaseX r k x f w0 d0 -> let b:=lastSide f u in
 exists obj len e,StepM d0 obj len e /\ olderX (r+1) (p4 (upperP k)) x b (w0+u*(PK k+3)+n-t+p+3+(if b then 1-x else 0)) (lin3e105_skel.rN (cr-bneed p)) e /\
  (forall R Rr,den R 0inf=Bword (PK k) cr (den Rr 0inf) -> den (runsL k os R) 0inf=obj (den Rr 0inf)).
Proof.
 intros p X01 Xf R0 R1 K Ser Ub Nb T8 W0 Gl Rg Bc (Clo & Chi) D0 b.
 destruct (wide_readX r k x f w0 t u n g os d0 X01 Xf R0 R1 K Ser Ub Nb T8 W0 Gl D0) as (c & obj & len & e1 & Step & Cc & M & Eq).
 fold b in Cc,M. rewrite Rg in Cc. change (4+3 mod 2) with 5 in Cc.
 set (w:=w0+u*(PK k+3)+n-t+(if b then 0 else 1-x)) in *.
 destruct (lin3h96_series.scales k u K Ub) as ((Big & B1 & B2) & PKe & UPe & Mu & Mu4 & _ & _ & _).
 assert (W1:w<=w0+u*(PK k+3)+n+1 /\ w0+u*(PK k+3)<=w+t) by (unfold w;destruct b;(clear - X01;lia)).
 assert (Qc:w+p+1<=lin3e707_train.ceiling k).
 { unfold lin3e707_train.ceiling,p. rewrite Nat.pow_2_r. rewrite PKe in *. clear - Mu W1 W0 Nb. nia. }
 assert (W66:66<=w) by (clear - W1 W0 Mu4 Big PKe T8;lia).
 assert (Go:exists e,BRead e1 (PK k) cr e /\ olderX (r+1) (p4 (upperP k)) x b (w0+u*(PK k+3)+n-t+p+3+(if b then 1-x else 0)) (rN (cr-bneed p)) e).
 { unfold w in *. destruct b;cbn [entryX olderX] in *.
   - rewrite Nat.add_0_r in M,Qc,W66.
     exact (older_K (r+1) k x (w0+u*(PK k+3)+n-t) c e1 cr X01 (proj1 R1) K ltac:(lia) Qc Bc (conj Clo Chi) ltac:(tauto) M).
   - assert (E:c=3) by (destruct Cc as [E|[E _]];[exact E|discriminate]). subst c.
     pose proof (compare_p4 (P0K k) (upperP k) ltac:(lia)) as Up.
     replace (w0+u*(PK k+3)+n-t+p+3+0) with (w0+u*(PK k+3)+n-t+(1-x)+p+(2+x)) by lia.
     exact (older_dead (r+1) k x true _ e1 cr X01 (proj1 R1) K W66 Qc Bc ltac:(fold p;lia) M). }
 destruct Go as (e & E & Mf).
 do 2 eexists. exists e. split;[exact (StepM_trans _ _ _ _ _ _ _ Step E)|]. split;[exact Mf|].
 intros R Rr HR. rewrite (Eq R),HR. reflexivity.
Qed.
End lin3xs8_wcore.

Module lin3zg_pinch.
(* the sweep and the first units behind a met pinch, for any tail series *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e37_lean lin3e137_cnt lin3e36_res lin3e35_kap lin3e96_ind lin3e478_moves lin3e331_unit lin3e707_train
 lin3e216_room lin3e93_sweep lin3e709_walk lin3e707_token lin3e223_place lin3e20_zone lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read
 lin3e332_append lin3e705_end lin3f01_trail lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3i39_walk lin3e368_origin
 lin3f11_walk lin3f10_stage lin3e108_l1s lin3e477_pair lin3e92_inv.
(* the pair, the sweep, the first unit and the marks: the state in front of any objects *)
Theorem pinch_any n h a objs R src :
 let m:=S n in let k:=level n in
 Nat.even m=false -> leftCount m=2 -> 4<=a -> firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
 TrL k (a+2*turnsLeft m h) (tailSeed m+1) (L6K k) objs R (lin3e451_pairs.residual k (a+2*turnsLeft m h) (leftCount m) (Lres m)) src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3i08_pass.startMeter m) m (phase_r 8 k true (sweep_size m+PK k+2+5)) (den (runsL k objs R)) dst.
Proof.
 intros m k Ev Two A4 Xa N Start.
 assert (O:Nat.odd m=true) by (unfold Nat.odd;rewrite Ev;reflexivity).
 assert (K:3<=k) by (unfold k,level;lia).
 pose proof (pinch_size m) as Sz. change (S m+2) with k in Sz.
 destruct (large_scale k K) as (Big & _). assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256) by (unfold lin3e707_train.ceiling;rewrite Nat.pow_2_r;lia).
 destruct (pair_index n h a A4 Xa N Two) as (Ea & N5 & Li). fold m k in Ea,N5,Li.
 rewrite Ea,Two in Start. unfold tailSeed in Start. rewrite Ev,Two in Start. change (2*2-1+1) with 4 in Start.
 pose proof (last_pair_split m false) as Z. cbv zeta in Z. rewrite Ev in Z.
 replace (m+3) with k in Z by (unfold k,level,m;lia). rewrite <-Li in Z.
 destruct (lin3e453_join.zero_to_pinch m (nnL m-1) 4 (L6K k) (runsL k objs R) src ltac:(lia) ltac:(lia)) as (mid & P0 & TZ);
   [unfold expOK;lia|replace (nnL m-1-2) with (nnL m-3) by lia;exact Z|exact Start|].
 destruct (lin3e455_front.sweep_zero m (nnL m-1) 4 _ _ mid O TZ) as (gz & Gz & W0 & G0 & n0 & Rp0 & Span & Run0).
 replace (nnL m-1-2) with (nnL m-3) in Gz,Run0 by lia. change (S m+2) with k in Gz,Run0. rewrite Li in Gz.
 pose proof (gap_broad m gz Ev) as Gb. cbv zeta in Gb. replace (m+3) with k in Gb by (unfold m,k,level;lia). specialize (Gb Gz).
 destruct (pair_cap m Ev) as (X5 & T5). change (S m+2) with k in X5,T5. set (i:=i0K k+(nnL m-3)) in *.
 assert (R8:rOK 8) by (unfold rOK;lia).
 pose proof (snugR_mono 5 8 k KV 1 _ 1 _ ltac:(lia) (swept_start m O (residue_one m))) as D0. set (q0:=sweep_size m) in *.
 destruct (first_unit 8 k q0 (sweptC m) (N.of_nat gz) R8 K ltac:(clear - Sz Big;lia) ltac:(clear - Sz PKe Cl;lia) D0 Gb) as (d1 & E1 & F1).
 destruct (lin3h94_lead.closing_train 8 k i 4 2 4 KE 1 (q0+PK k+2) _ d1 R8 K
   ltac:(discriminate) ltac:(lia) ltac:(lia) X5 T5 ltac:(clear - Sz Big;lia)
   ltac:(clear - Sz PKe Cl;lia) F1) as (d2 & V2 & F2).
 change (vtrain d1 (GsT k i 4 (L6K k))=Some d2) in V2.
 replace (q0+PK k+2+4+1) with (q0+PK k+2+5) in F2 by lia.
 assert (Mt:meter (lin3i08_pass.startMeter m) (sweptC m) W0 G0 n0).
 { apply meter_start;[exact Rp0|]. unfold lin3e757_bound.span,lin3i08_pass.startMeter,m. unfold m in Span. rewrite Span. clear;lia. }
 destruct (met_run _ m _ _ _ _ _ _ _ (den (runsL k objs R) 0inf)
   (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ E1:StepM _ (lin3e51_sweepv.objsV [lastA k gz]) _ _) (trainM_ok _ _ _ V2)) Rp0 Mt) as (W' & G' & t' & Rp' & X & Mt').
 cbv beta in X. rewrite <-!markers,<-(read_full k i 4 (L6K k) _ K X5),<-as_A in X.
 eexists. split;[exact (progress_trans _ _ _ _ P0 (progress_evstep_trans _ _ _ _ Run0 X))|].
 exists d2,W',G',t'. exact (conj F2 (conj Rp' (conj eq_refl Mt'))).
Qed.
(* ... in front of a trail *)
Theorem pinch_start n h a t g R src :
 let m:=S n in let k:=level n in
 Nat.even m=false -> leftCount m=2 -> 4<=a -> firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
 tailAt n (Lres m) h a t g R src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3i08_pass.startMeter m) m (phase_r 8 k true (sweep_size m+PK k+2+5))
   (den (runsL k (trlO k (i0K k+(a-2)) t g [] (plan k (tailOffset m) (turnsLeft m h-1))) R)) dst.
Proof.
 intros m k Ev Two A4 Xa N Start. apply (pinch_any n h a _ R src Ev Two A4 Xa N). unfold tailAt in Start. cbv zeta in Start.
 rewrite (reset_G k) in Start by (intro C;apply (f_equal (@length _)) in C;rewrite plan_length in C;discriminate). exact Start.
Qed.
(* over the frozen word behind the series, from the state in front of it *)
Import lin3e105_skel lin3e111_int lin3e0_fastphi lin3e35_hcr lin3e17_val lin3e707_cost lin3e709_body lin3e709_stage lin3e714_reserve.
Lemma dead_entry r k x (b:bool) q c g s :
 x<=1 -> lin3f10_guard.rOK r -> 3<=k -> 64<=q -> q+PK k+1<=lin3e707_train.ceiling k -> (c=2 \/ c=4) -> (p4 (PK k)<=Z.of_N g<=64*p4 (upperP k))%Z ->
 (if b then lin3e714_reserve.margin r (p4 (upperP k)) K1 (1-x) q c else lin3e714_reserve.margin r (p4 (upperP k)) KE x q c) s ->
 exists d,vobj s (view k (OFull (g,[])))=Some d /\
  (if b then lin3e714_reserve.margin r (p4 (upperP k)) KE x (q+PK k+(3-x)) (lin3e105_skel.rN g) d else lin3e714_reserve.margin r (p4 (upperP k)) KV x (q+PK k+3) (lin3e105_skel.rN g) d).
Proof.
 intros X01 R0 K Q C Cc (Lo & Hi) F. destruct (large_scale k K) as (Big & A & B).
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia). assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (Y:(p4 (PK k)<=p4 (upperP k))%Z) by (apply compare_p4;lia).
 assert (Lm:q+PK k+1<=lin3e714_train.limit (upperP k)).
 { unfold lin3e714_train.limit,lin3e707_train.ceiling in *. rewrite Nat.pow_2_r in *. rewrite UPe,PKe in *. nia. }
 assert (Sc:(lin3e111_marg.BQ (q+PK k)<=p4 (P0K k))%Z).
 { apply small_cost;[lia|]. unfold lin3e707_train.ceiling in C. lia. }
 assert (U:forall j h,j<>KV -> lin3e714_reserve.margin r (p4 (upperP k)) j h q c s ->
   exists a,vtrain s (dtsN (S (P0K k+P0K k+1)))=Some a /\ lin3e714_reserve.margin r (p4 (upperP k)) j h (q+PK k) 2 a).
 { intros j h J M. destruct (six_bound _ _ (le_n (P0K k+P0K k+1))) as (L & H).
   assert (P1:P0K k+P0K k+1<=PK k) by lia. pose proof (compare_p4 _ _ P1) as Pc.
   destruct (lin3f10_guard.marker_r r (p4 (upperP k)) j h q c s (6*LpF (P0K k+P0K k+1))%N R0 ltac:(lia) Q J M) as (a & E & M1).
   - destruct Cc;subst c;(destruct j;[exact (N2Z.is_nonneg _)|exact L|contradiction]).
   - lia.
   - rewrite six_res in M1.
     destruct (lin3e714_train.scale_six r (upperP k) j h (P0K k+P0K k+1) (proj1 R0) ltac:(lia) J ltac:(lia) (S q) a ltac:(lia) ltac:(lia) M1) as (d & E2 & M2).
     exists d. cbn [dtsN vtrain]. rewrite E. split;[exact E2|]. replace (q+PK k) with (S q+(P0K k+P0K k+1)) by lia. exact M2. }
 replace (S (P0K k+P0K k+1)) with (PK k) in U by lia. unfold view. cbn [vobj core lastG].
 assert (V:forall j h j1 h1 e,j<>KV -> lin3e714_reserve.margin r (p4 (upperP k)) j h q c s -> kend (j,h,q+PK k,2) true (lin3e105_skel.rN g)=Some (j1,h1,e+(q+PK k),lin3e105_skel.rN g) ->
   exists d,match vtrain s (dtsN (PK k)) with Some a=>vend a true g | None=>None end=Some d /\ lin3e714_reserve.margin r (p4 (upperP k)) j1 h1 (q+PK k+e) (lin3e105_skel.rN g) d).
 { intros j h j1 h1 e J M Ke. destruct (U j h J M) as (a & E & M1). rewrite E,(Nat.add_comm (q+PK k) e).
   apply (lin3f10_guard.end_r r) with (k:=j) (h:=h) (q:=q+PK k);try exact R0;try exact M1;try exact J;try exact Ke;lia. }
 destruct x as [|[|x]];[| |exfalso;clear -X01;lia];destruct b;(refine (V _ _ _ _ _ _ F _);[discriminate|reflexivity]).
Qed.
End lin3zg_pinch.

Module lin3i08_root.
(* Lift the register walk over any list of saved gaps to an actual
   machine run. This also covers an empty list and its incoming residue. *)
Import lin3r_rules lin3b2_rle lin3e35_kap lin3f10_guard lin3e331_unit lin3e93_sweep lin3e20_zone lin3e223_place
 lin3e714_train lin3e715_saved lin3i03_meter lin3i42_link.
Theorem met_gaps M m f q gs (R:list run) (src:Q*tape) :
 let P:=upperP (S m+2) in let j:=length gs in
 128<=P -> Forall (taggedGap P) gs -> 64<=q -> q+j<=limit P -> gapsOKG f j ->
 metAt M m (stateG 9 P f q) (den (trailRuns gs R)) src ->
 exists dst,src -[tm]->* dst /\ metAt M m (stateG 9 P (gapsG f j) (q+j-gapAdjG f j)) (den R) dst.
Proof.
 intros P j P0 Tg Q Lim Ok En.
 refine (met_step M m _ _ _ (den R) src _ En). intros s H.
 destruct (gaps_G 9 P f gs q s ltac:(unfold rOK;lia) P0 Tg Q Lim Ok H) as (e & V & Me).
 do 2 eexists. exists e. split;[exact (trainM_ok _ _ _ V)|]. split;[exact Me|].
 rewrite trailRuns_den,markers. reflexivity.
Qed.
End lin3i08_root.

Module lin3i47_metfront.
Import lin3r_rules lin3b2_rle lin3e35_kap lin3e331_unit lin3e714_reserve lin3e223_place lin3e20_zone lin3f27_link lin3e93_sweep lin3h97_link
 lin3e714_train lin3e715_saved lin3i39_rows lin3i03_meter lin3i42_link.
(* With no markers left, the first row itself accepts the incoming residue. *)
Definition frontR mg P fr q s := exists c,margin mg (p4 P) (fK fr) (sH fr) q c s.
End lin3i47_metfront.

Module lin3i03_fold.
Import lin3r_rules lin3e221_loop lin3e36_res lin3e108_l1s lin3e137_cnt lin3e368_origin lin3e451_pairs lin3e96_ind lin3e330_five lin3h94_tail
 lin3e79_pop lin3h94_fold lin3e760_fold.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* With a single pair left, the child and fold both arrive at the
   same indexed tail. Only the subsequent machine step uses parity. *)
Lemma single_tail o n h a t g R c :
 let m:=S n in let k:=level n in let d:=tailSeedO o m+1 in
 leftCountO o m=1 -> firstIndex o h=i0K k+a -> 2*h+4<=cntA m o ->
 tailAtO o n (Lres m) h a t g R c ->
 lin3e92_inv.expOK (i0K k+(nnL m-2)) (d+1) /\
 lin3e94_trunc.TrS k (nnL m) d (trlG k g (finalPlanO o n h)) (rearRunsO o n h a t g R)
   (lin3e326_suffix.last_left k (nnL m) (Lres m)) c.
Proof.
 intros m k d One I N Start. split.
 - pose proof (proj1 (lin3e707_lead.last_mark m 1 ltac:(lia))) as X.
   unfold d,tailSeedO. rewrite One. destruct (Nat.even m);exact X.
 - assert (Z:a+2*turnsLeftO o m h=nnL m).
   { destruct (turns_specO o m h N) as (_ & T).
     pose proof (lin3e706_shape.stack_eqO o m) as H. change (S m+2) with k in H.
     unfold firstIndex in I. lia. }
   unfold tailAtO in Start. cbv zeta in Start. fold k m in Start. rewrite Z,One in Start.
   unfold residual in Start. cbn [seq map] in Start.
   rewrite (proj1 (lin3e79_pop.chk_shift k (nnL m) ltac:(unfold k,level;lia))) in Start. exact Start.
Qed.
Theorem met_final_foldO o n h a t g R c :
 let m:=S n in let k:=level n in
 Nat.even m=true -> leftCountO o m=1 ->
 firstIndex o h=i0K k+a -> 2*h+4<=cntA m o ->
 tailAtO o n (Lres m) h a t g R c ->
 exists dst,c -[tm]->+ dst /\
  metFold m (tailSeedO o m+1) (trlG k g (finalPlanO o n h)) (rearRunsO o n h a t g R) dst.
Proof.
 intros m k E One I N Start.
 destruct (single_tail o n h a t g R c One I N Start) as (Exp & Tail).
 pose proof (retain_single m (tailSeedO o m+1) (trlG k g (finalPlanO o n h))
   (rearRunsO o n h a t g R) c E ltac:(lia) Tail) as H.
 exact (met_singleton_fold m (tailSeedO o m+1) _ _ _ E Exp H).
Qed.
End lin3i03_fold.

Module lin3i16_three.
Import lin3e221_loop lin3r_rules lin3e134_tok lin3e705_end lin3f02_child.
Lemma three_left n : level n mod 4=3 -> Nat.even (S n)=true /\ leftCount (S n)=1.
Proof.
 intro K. unfold level in K. replace (S (S n)+2) with (n+4) in K by lia.
 pose proof (Nat.div_mod_eq (n+4) 4) as D. pose proof (Nat.div_mod_eq (S n) 4) as E.
 pose proof (Nat.mod_upper_bound (S n) 4 ltac:(lia)) as B.
 assert (M:S n mod 4=0) by lia.
 split.
 - assert (X:S n=2*(2*(S n/4))) by lia. rewrite X. rewrite Nat.even_mul. reflexivity.
 - apply lin3f02_child.left_one. left. exact M.
Qed.
End lin3i16_three.

Module lin3f02_site.
Import lin3e221_loop lin3r_rules lin3e36_res lin3e705_end lin3f02_child.
Lemma four_single n : level n mod 4=0 -> Nat.even (S n)=false /\ leftCount (S n)=1.
Proof.
 intro H0. assert (H:(n+4) mod 4=0) by (replace (n+4) with (level n) by (unfold level;lia);exact H0).
 pose proof (Nat.div_mod_eq (n+4) 4) as D. rewrite H in D.
 set (d:=(n+4)/4) in *.
 assert (M:S n mod 4=1).
 { symmetry. apply (Nat.mod_unique _ 4 (d-1) 1);lia. }
 split;[|apply left_one;right;exact M].
 assert (Z:Nat.odd (S n)=true) by (apply Nat.odd_spec;exists (2*(d-1));lia).
 unfold Nat.odd in Z. destruct (Nat.even (S n));[discriminate|reflexivity].
Qed.
End lin3f02_site.

Module lin3x07_ffold.
(* The two fold openings agree for any suffix of the trail. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e137_cnt lin3e368_origin lin3e36_res lin3e35_kap lin3e96_ind lin3f10_guard lin3h94_fold lin3i03_meter
 lin3x04_series lin3i03_fold lin3i03_lead lin3e93_sweep lin3h94_tail.
Theorem fold_openO o n : let k:=level n in let m:=S n in Nat.even m=true -> lin3h94_tail.leftCountO o m=1 -> forall h a t g R (Q:sst->Prop) Rr,
  firstIndex o h=i0K k+a -> 2*h+4<=cntA m o ->
  (forall d0,phaseX 8 k 1 false (PK k+7) d0 -> exists obj len e,StepM d0 obj len e /\ Q e /\ den (lin3h94_fold.rearRunsO o n h a t g R) 0inf=obj (den Rr 0inf)) ->
  forall src,tailAtO o n (Lres m) h a t g R src ->
  exists dst,src -[tm]->+ dst /\ metAt (lin3e395_band.initial_width m) m Q (den Rr) dst.
Proof.
 intros k m Ev One h a t g R Q Rr Xa N Go src Start.
 destruct (lin3i03_fold.met_final_foldO o n h a t g R src Ev One Xa N Start) as (c2 & R2 & F).
 destruct (lin3i03_lead.met_pass_frontO o n h a t g R c2 Ev One F) as (mid & R3 & Fr).
 destruct (met_step _ m _ Q _ (den Rr) mid Go Fr) as (dst & R4 & Md).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ R2 R3) R4)|exact Md].
Qed.
End lin3x07_ffold.

Module lin3x04_pass.
Import lin3b2_rle lin3e20_zone lin3e712_rest lin3e223_place lin3e36_res lin3e35_kap lin3e331_unit lin3f10_guard lin3e714_reserve lin3e707_cost
 lin3e714_train lin3e707_token lin3f16_older lin3f17_row lin3e93_sweep.
(* The child starts with head digit zero. Its three possible exits are
   the same fronts used by all the other saved-gap reads. *)
Import lin3f27_link.
Definition XE := FE.
Definition XK := F1.
Definition XV := FV.
Definition exitAt x mg Y w c := margin mg Y (fK x) (headDigit x 0) w c.
Definition exitF x := match x with F1=>true | _=>false end.
(* Only FV needs a saved marker to become a row front. *)
Theorem older_any k q rear x w c s :
 let P:=upperP k in let L:=length (previousGaps k q) in
 7<=k -> (0<L \/ x<>XV) -> 64<=w -> w+L<=limit P ->
 (x=XV -> c=3) -> exitAt x 18 (p4 P) w c s ->
 exists e obj len,lin3f79_base.StepOKL s obj len e /\
  rowAt 19 P (exitF x) (w+L-gapAdj x L) (match L with 0=>c | S _=>3 end) e /\
  den (trailRuns (previousGaps k q) rear) 0inf=obj (den rear 0inf).
Proof.
 intros P L K7 Can Q Lim Cc M0.
 destruct (large_scale k ltac:(lia)) as (Big & _).
 assert (P128:128<=P) by (unfold P,upperP,Pnx,PK;(clear - Big;lia)).
 destruct (lin3e735_plain.saved_gaps k q ltac:(lia)) as (_ & Tg).
 pose proof (lin3i06_rear.margin_mono 18 19 (p4 P) _ _ _ _ _ ltac:(lia) (p4_nonneg _) M0) as M.
 destruct (gaps_from 19 P 0 x c _ w s ltac:(lia) P128 Tg Q Lim Cc M) as (e & E & Me).
 exists e. do 2 eexists. split;[exact (lin3f79_base.vtrainC_okL _ _ _ E)|]. split.
 - fold L in Me. destruct x,L;try exact Me. destruct Can;[lia|contradiction].
 - rewrite trailRuns_den,markers. reflexivity.
Qed.
End lin3x04_pass.

Module lin3xv3_num.
(* the numbers of a cascade with a small gap behind the train.
   gapSizeR   : 256 X^2 .. 40 p4 (upperP) cells, 3 mod 4 (CrossFour's `produced`, lin3f14_gap.cycle_band; the big gap of the other stops too);
   dropsRearG : the markers vs, a gap g (0 mod 4) and the frozen word WOv(p+1), p = 2PK+2-length vs, priced by any Price. *)
Import lin3b2_rle lin3e35_kap lin3e707_token lin3e105_skel lin3e223_place lin3e93_sweep lin3xt6_core.
Local Notation rN := lin3e105_skel.rN.
Local Notation bneedG := lin3e126_foldz.bneedG.
Local Notation bchkG := lin3e126_foldz.bchkG.
Definition gapSizeR ka w := (256*(p4 (PK ka)*p4 (PK ka))<=Z.of_nat w<=40*p4 (upperP ka) /\ Z.of_nat w mod 4=3)%Z.
Definition dropsRearG (Price:nat->nat->Prop) ka (vs:list N) (g:N) p rest (R Rr:list run) :=
 p+length vs=2*PK ka+2 /\ P0K ka+1<=p /\ Forall (lin3e707_token.broad ka) vs /\ (p4 (P0K ka)<=Z.of_N g<=64*p4 (upperP ka))%Z /\ rN g=0 /\
 den R 0inf=lin3m2_ahalf.WOv (S p) *> [S0]^^rest *> den Rr 0inf /\ Price p rest.
End lin3xv3_num.
