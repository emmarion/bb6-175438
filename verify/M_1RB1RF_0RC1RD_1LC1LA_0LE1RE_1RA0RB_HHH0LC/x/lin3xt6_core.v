From BusyCoq Require BB62 Helper Individual62.
From L3 Require lin3b2_rle lin3d28_dd lin3d31_child lin3e0_fastphi lin3e105_skel lin3e108_l1 lin3e108_l1s lin3e111_int lin3e111_marg lin3e12_ret lin3e17_val lin3e20_zone lin3e331_unit lin3e35_kap lin3e707_cost lin3e707_token lin3e707_train lin3e709_body lin3e709_render lin3e709_stage lin3e709_walk lin3e714_reserve lin3e93_sweep lin3f10_body lin3f10_cycle lin3f10_guard lin3f10_stage lin3f13_dead lin3h96_walk lin3i03_meter lin3v21_tight.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require lin3f79_base lin3f11_walk.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3d28_dd lin3e12_ret lin3e17_val lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e0_fastphi lin3e108_l1s lin3e35_kap lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e707_train lin3e709_render lin3e709_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e108_l1 lin3e12_ret lin3e20_zone lin3d31_child lin3v21_tight lin3e111_marg lin3e714_reserve lin3f10_guard lin3f10_body lin3f10_stage lin3f10_cycle lin3f13_dead lin3h96_walk lin3i03_meter lin3e709_body lin3e331_unit lin3e105_skel lin3e93_sweep.
Local Open Scope nat_scope.
From L3 Require Import lin3f11_walk.
From L3 Require lin3v21_three lin3e111_marg lin3f14_child lin3f14_frozen lin3v16_word lin3e51_sweepv lin3f79_base lin3e105_skel.
From L3 Require Import lin3e37_lean lin3e51_wakef lin3e708_shape lin3e213_train lin3e216_room lin3e223_place lin3e136_foldv lin3e731_render lin3e17_law lin3e714_train lin3e93_sweep.
Local Open Scope nat_scope.
(* lin3xt6_core: ROUTE-FREE.  The register's pass over a trail whose head is a LEAN unit (lin3v21_tight.seriesT), that unit's death end, and the frozen word behind it, for the registers of all routes at once.
   x = the head digit the register carries on KE / KV (its K1 carries 1-x): x = 1 on the pinch, the fold and the line, x = 0 on the child.
   StepB = both step relations in use (StepM of the metered routes, StepOKL of the child); phaseX r k 1 = lin3f10_stage.phase_r, phaseX r k 0 = lin3f11_walk.phaseM.
   Texts merged here: lin3v21_walk.series_walkT, lin3xk0_walk.series_walkTM; the middles of lin3xp0_three.three_pinch_strip, lin3xq9_fold.three_trailS_strip, lin3xk0_exit.three_exit_lean. *)
Definition StepB (s:sst) (obj:side->side) (len:nat) (e:sst) : Prop := StepM s obj len e /\ lin3f79_base.StepOKL s obj len e.
Lemma StepB_trans s o1 a1 s1 o2 a2 s2 : StepB s o1 a1 s1 -> StepB s1 o2 a2 s2 -> StepB s (fun r=>o1 (o2 r)) (a1+a2) s2.
Proof. intros [A B] [C D]. split;[exact (StepM_trans _ _ _ _ _ _ _ A C)|exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ B D)]. Qed.
Lemma trainB hs s s' : vtrain s hs=Some s' -> StepB s (lin3d25_train.trainR (List.map N.to_nat hs)) (lin3e107_cfold.tlenN hs) s'.
Proof. intro H. split;[exact (trainM_ok _ _ _ H)|exact (lin3f79_base.vtrainC_okL _ _ _ H)]. Qed.
Lemma wordB k o s d : lin3e93_sweep.vobj s (view k o)=Some d -> StepB s (wordSide k o) (lin3e107_cfold.olen [view k o]) d.
Proof. intro H. split;[exact (wordM_law _ _ _ _ H)|exact (lin3f79_base.word_lawL _ _ _ _ H)]. Qed.
Lemma endB s g d : lin3e93_sweep.vend s true g=Some d -> StepB s (lin3e51_sweepv.objsV [lin3e51_sweepv.OA [] g]) (lin3e107_cfold.olen [lin3e51_sweepv.OA [] g]) d.
Proof. intro H. assert (E:lin3e93_sweep.vobj s (lin3e51_sweepv.OA [] g)=Some d) by exact H. split;[exact (fullM_motion _ _ _ _ E)|exact (lin3f79_base.full_motionL _ _ _ _ E)]. Qed.
Lemma itemB s it d : vitemV s it=Some d -> StepB s (itemV it) (lin3e136_foldv.ilenV1 it) d.
Proof. intro H. split;[exact (vitemVM_ok _ _ _ H)|exact (lin3f79_base.vitemVC_okL _ _ _ H)]. Qed.
Definition phaseX r k (x:nat) (f:bool) q := if f then snugR r k KE x q 2 else snugR r k K1 (1-x) q 2.
Definition gainX (x:nat) (f:bool) := match x with 0 => gainM f | _ => 2 end.
Definition offX (x:nat) (f:bool) u := match x with 0 => offM f u | _ => 1 end.
Lemma offX_step x f u : 1<=u -> offX x f (S u)+2=offX x (negb f) u+gainX x f.
Proof. intro U. destruct x;cbn [offX gainX];[exact (offM_step f u U)|reflexivity]. Qed.
Lemma offX_one x f : offX x f 1=1.
Proof. destruct x;reflexivity. Qed.
Lemma whole_readX r k t m o x f q s : x<=1 ->
 rOK r -> 3<=k -> 64<=q -> q+PK k+3+(t-m)<=lin3e707_train.ceiling k ->
 m+3<=t -> emitted k (L6K k) t m o -> phaseX r k x f q s ->
 exists a d,lin3e93_sweep.vobj s (view k o)=Some a /\ vtrain a (pending o)=Some d /\
 phaseX r k x (negb f) (q+PK k+(t-m)+gainX x f) d.
Proof.
 intros X R K Q C M D F. destruct x as [|[|x]];[| |exfalso;clear -X;lia].
 - assert (F1:phaseM r k f q s) by (destruct f;exact F).
   destruct (whole_readM r k t m o f q s R K Q C M D F1) as (a & d & E & V & A). exists a,d. split;[exact E|]. split;[exact V|]. destruct f;exact A.
 - assert (F1:phase_r r k f q s) by (destruct f;exact F).
   destruct (whole_read_r r k t m o f q s R K Q C M D F1) as (a & d & E & V & A). exists a,d. split;[exact E|]. split;[exact V|].
   cbn [gainX]. replace (q+PK k+(t-m)+2) with (q+PK k+2+(t-m)) by (clear;lia). destruct f;exact A.
Qed.
Theorem series_walkX r k G n t u os x : x<=1 ->
 rOK r -> 3<=k -> seriesT k G n t u os ->
 forall f q s,64<=q -> q+u*(PK k+3)+n+1+offX x f u<=lin3e707_train.ceiling k+t ->
 phaseX r k x f q s ->
 let b:=lastSide f u in
 exists d w obj len,
  StepB s obj len d /\ phaseX r k x b w d /\
  w+3+t=q+u*(PK k+3)+n+offX x f u /\
  (forall R,den (runsL k os R) 0inf=obj (Dd *> [S0]^^(N.to_nat G) *> den R 0inf)).
Proof.
 intros X01 R0 K H. induction H as [m p tt M N Pp Bt | t u os m o H IH M N D];intros f q s Q C F b.
 - rewrite Nat.mul_1_l in C |- *. rewrite offX_one in *.
   assert (J:forall j h,j<>KV -> snugR r k j h q 2 s ->
     exists d,vtrain s (fast_lean p (PK k-p-1) tt++dtsN p)=Some d /\ snugR r k j h (q+PK k+1) 2 d).
   { intros j h Jv Fj. exact (lean_read_r r k p tt j h q s R0 K Jv Q ltac:(lia) Pp Bt Fj). }
   assert (U:b=f) by (unfold b,lastSide;destruct f;reflexivity). rewrite U.
   assert (X:exists d,vtrain s (fast_lean p (PK k-p-1) tt++dtsN p)=Some d /\ phaseX r k x f (q+PK k+1) d).
   { destruct f;cbn [phaseX] in *;apply J;[discriminate|exact F|discriminate|exact F]. }
   destruct X as (d & V & A).
   exists d,(q+PK k+1). do 2 eexists. split;[exact (trainB _ _ _ V)|].
   split;[exact A|]. split;[lia|].
   pose proof (proj1 (large_scale k K)) as U0.
   intro R. cbn [runsL trailRuns]. unfold leanRuns.
   rewrite trailRuns_den,trRuns_den,endRuns_den.
   rewrite lean_fast,markers,map_app,lin3d31_child.trainR_app,dts_train by lia. reflexivity.
 - rewrite Nat.mul_succ_l in C |- *.
   destruct (seriesT_bound _ _ _ _ _ _ H) as (Bd & U1).
   pose proof (offX_step x f u U1) as OS.
   assert (G3:1<=gainX x f<=3) by (destruct x;cbn [gainX];[unfold gainM;destruct f;lia|lia]).
   assert (O1:offX x (negb f) u<=2) by (destruct x;cbn [offX];[unfold offM;destruct (Nat.even u),(negb f);lia|lia]).
   assert (Ub:PK k+3<=u*(PK k+3)) by (rewrite <-(Nat.mul_1_l (PK k+3)) at 1;apply Nat.mul_le_mono_r;exact U1).
   destruct (whole_readX r k t m o x f q s X01 R0 K Q ltac:(lia) N D F) as (a & d & E & V & A).
   set (q1:=q+PK k+(t-m)+gainX x f) in *.
   destruct (IH (negb f) q1 d ltac:(unfold q1;lia) ltac:(unfold q1;lia) A)
     as (e & w & obj & len & L & Uu & I & Eq).
   unfold b. rewrite nextSide.
   pose proof (StepB_trans _ _ _ _ _ _ _ (wordB _ _ _ _ E) (StepB_trans _ _ _ _ _ _ _ (trainB _ _ _ V) L)) as P.
   exists e,w. do 2 eexists. split;[exact P|].
   split;[exact Uu|]. split;[unfold q1 in I;lia|].
   intro R. rewrite (render_word _ _ _ _ _ _ _ K D),Eq,markers. reflexivity.
Qed.
(* the lean unit's death end (closing gap reduced to gl) and the frozen word: whatever side the register arrives on it leaves in K1, head digit 1-x, the residue of the word; the exit size does not depend on x or on the side *)
Theorem lean_word r k x f w0 t u n gl os cr d0 : let p:=2*PK k+3 in
 x<=1 -> (x=0 -> f=false) -> rOK r -> rOK (r+1) -> 3<=k ->
 seriesT k gl n t u os -> 4<=u<=P0K k -> 1<=n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 (p4 (P0K k)<=Z.of_N gl<=64*p4 (upperP k))%Z -> lin3e105_skel.rN gl=3 ->
 bchk p cr=true -> (p4 (upperP k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k))%Z ->
 phaseX r k x f w0 d0 ->
 exists q obj len e,StepB d0 obj len e /\ q+t=w0+u*(PK k+3)+n+p+3 /\
  lin3e714_reserve.margin (r+1) (p4 (upperP k)) K1 (1-x) q (lin3e105_skel.rN (cr-bneed p)) e /\
  (forall R Rr,den R 0inf=itemV (Bword (PK k) cr) (den Rr 0inf) -> den (runsL k os R) 0inf=obj (den Rr 0inf)).
Proof.
 intros p X01 Xf R0 R1 K Ser (U4 & Ub) (N1 & Tb) T8 (W0l & W0h) (Lr & Gl1) Gl2 Bc (Clo & Chi) D0.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia. }
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by lia.
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (O2:offX x f u<=2) by (destruct x;cbn [offX];[unfold offM;destruct (Nat.even u),f;lia|lia]).
 destruct (series_walkX r k gl n _ u _ x X01 R0 K Ser f w0 d0 W0l ltac:(lia) D0) as (d1 & w1 & obj & len & Step & Ph & W0 & Eq).
 set (b:=lastSide f u) in *.
 assert (Ob:x=0 -> offX x f u=if b then 2 else 1).
 { intro X0. pose proof (Xf X0) as Ef. unfold b,lastSide. rewrite Ef,X0. cbn [offX]. unfold offM. destruct (Nat.even u);reflexivity. }
 assert (O1:x=1 -> offX x f u=1) by (intros ->;reflexivity).
 assert (Lim:w1+p+6<=lin3e714_train.limit (upperP k)).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe. unfold p. rewrite PKe in *. clear -W0 Mu Mv Tb Sq O2 W0h. nia. }
 assert (Qc:w1+p+6<=(4*P0K k+16)^2).
 { rewrite Nat.pow_2_r. unfold p. rewrite PKe in *. clear -W0 Mu Mv Tb Sq O2 W0h. nia. }
 assert (W66:4*PK k+42<=w1) by (clear -W0 Mu4 PKe Big W0l T8 N1;lia).
 assert (Bq:forall y,y<=w1+p+6 -> (lin3e111_marg.BQ y<=p4 (P0K k))%Z).
 { intros y Hy. exact (small_cost (P0K k) y ltac:(lia) ltac:(lia)). }
 pose proof (LpN_Z p) as Lz. rewrite <-p4_eq,fourS in Lz.
 pose proof (compare_p4 (P0K k) p ltac:(unfold p;lia)) as Cp.
 pose proof (compare_p4 p (upperP k) ltac:(unfold p;lia)) as Cu.
 pose proof (compare_p4 (PK k) (upperP k) ltac:(lia)) as Up.
 pose proof (Bq w1 ltac:(lia)) as V0. pose proof (Bq (2+w1) ltac:(lia)) as V1. pose proof (Bq (3+w1) ltac:(lia)) as V2.
 pose proof (Bq (2+w1+p) ltac:(lia)) as V3. pose proof (Bq (3+w1+p) ltac:(lia)) as V4.
 pose proof (Bq (2+w1+p+1) ltac:(lia)) as V5. pose proof (Bq (3+w1+p+1) ltac:(lia)) as V6. pose proof (Bq (3+w1-1+p) ltac:(lia)) as V7.
 assert (X0:(0<=p4 (PK k))%Z) by lia. assert (Rp:(1<=r)%Z) by (unfold rOK in R0;lia).
 pose proof (lin3f14_child.lift_ok r (upperP k) w1 R0 ltac:(lia)) as Lf.
 assert (Fin:exists d2 e q,lin3e93_sweep.vend d1 true gl=Some d2 /\ vitemV d2 (Bword (PK k) cr)=Some e /\ q+t=w0+u*(PK k+3)+n+p+3 /\
   lin3e714_reserve.margin (r+1) (p4 (upperP k)) K1 (1-x) q (lin3e105_skel.rN (cr-bneed p)) e).
 { destruct x as [|[|x]];[| |exfalso;clear -X01;lia];cbn [Nat.sub].
   - specialize (Ob eq_refl). rewrite Ob in W0. destruct b;cbn [phaseX] in Ph;unfold snugR in Ph.
     + pose proof (lift_reserve r _ (p4 (upperP k)) _ _ _ _ _ Rp X0 ltac:(lia) Lf Ph) as P18.
       destruct (end_r (r+1) (p4 (upperP k)) KE 0 w1 d1 gl KV 0 (3+w1) R1 ltac:(lia) ltac:(lia) ltac:(discriminate) P18 ltac:(lia) ltac:(lia) eq_refl) as (d2 & E2 & M2).
       rewrite Gl2 in M2.
       destruct (lin3f14_frozen.frozen_word (r+1) (upperP k) (PK k) false (3+w1) d2 cr R1
         ltac:(lia) ltac:(fold p;unfold p;lia) ltac:(lia) ltac:(fold p;lia) ltac:(fold p;lia) ltac:(fold p;lia) Bc ltac:(fold p;lia) M2) as (e & E & Mf).
       cbv zeta in Mf. fold p in Mf. exists d2,e. eexists. split;[exact E2|]. split;[exact E|]. split;[|exact Mf]. lia.
     + pose proof (lift_reserve r _ (p4 (upperP k)) _ _ _ _ _ Rp X0 ltac:(lia) Lf Ph) as P18.
       destruct (end_r (r+1) (p4 (upperP k)) K1 1 w1 d1 gl KE 0 (3+w1) R1 ltac:(lia) ltac:(lia) ltac:(discriminate) P18 ltac:(lia) ltac:(lia) eq_refl) as (d2 & E2 & M2).
       rewrite Gl2 in M2.
       destruct (lin3f14_frozen.frozen_word (r+1) (upperP k) (PK k) true (3+w1) d2 cr R1
         ltac:(lia) ltac:(fold p;unfold p;lia) ltac:(lia) ltac:(fold p;lia) ltac:(fold p;lia) ltac:(fold p;lia) Bc ltac:(fold p;lia) M2) as (e & E & Mf).
       cbv zeta in Mf. fold p in Mf. exists d2,e. eexists. split;[exact E2|]. split;[exact E|]. split;[|exact Mf]. lia.
   - specialize (O1 eq_refl). rewrite O1 in W0. destruct b;cbn [phaseX] in Ph;unfold snugR in Ph.
     + pose proof (lift_reserve r _ (p4 (upperP k)) _ _ _ _ _ Rp X0 ltac:(lia) Lf Ph) as P9.
       destruct (end_r (r+1) (p4 (upperP k)) KE 1 w1 d1 gl KV 1 (3+w1) R1 ltac:(lia) ltac:(lia) ltac:(discriminate) P9 ltac:(lia) ltac:(lia) eq_refl) as (d2 & E2 & M2).
       rewrite Gl2 in M2.
       destruct (lin3v16_word.frozen_dead (r+1) (upperP k) (PK k) false (3+w1) d2 cr
         R1 ltac:(lia) ltac:(fold p;unfold p;lia) ltac:(lia) ltac:(fold p;lia)
         ltac:(fold p;lia) ltac:(fold p;lia) Bc ltac:(fold p;lia) ltac:(fold p;lia) M2) as (e & E & Mf).
       cbv zeta in Mf. fold p in Mf. exists d2,e. eexists. split;[exact E2|]. split;[exact E|]. split;[|exact Mf]. lia.
     + pose proof (lift_reserve r _ (p4 (upperP k)) _ _ _ _ _ Rp X0 ltac:(lia) Lf Ph) as P9.
       destruct (end_r (r+1) (p4 (upperP k)) K1 0 w1 d1 gl KE 1 (2+w1) R1 ltac:(lia) ltac:(lia) ltac:(discriminate) P9 ltac:(lia) ltac:(lia) eq_refl) as (d2 & E2 & M2).
       rewrite Gl2 in M2.
       destruct (lin3v16_word.frozen_dead (r+1) (upperP k) (PK k) true (2+w1) d2 cr
         R1 ltac:(lia) ltac:(fold p;unfold p;lia) ltac:(lia) ltac:(fold p;lia)
         ltac:(fold p;lia) ltac:(fold p;lia) Bc ltac:(fold p;lia) ltac:(fold p;lia) M2) as (e & E & Mf).
       cbv zeta in Mf. fold p in Mf. exists d2,e. eexists. split;[exact E2|]. split;[exact E|]. split;[|exact Mf]. lia. }
 destruct Fin as (d2 & e & q & E2 & E & Q & Mf).
 pose proof (StepB_trans _ _ _ _ _ _ _ Step (StepB_trans _ _ _ _ _ _ _ (endB _ _ _ E2) (itemB _ _ _ E))) as Run.
 exists q. do 2 eexists. exists e. split;[exact Run|]. split;[exact Q|]. split;[exact Mf|].
 intros R Rr HR. cbv beta. rewrite <-HR,lin3v21_three.end_obj,<-(Eq R). reflexivity.
Qed.
