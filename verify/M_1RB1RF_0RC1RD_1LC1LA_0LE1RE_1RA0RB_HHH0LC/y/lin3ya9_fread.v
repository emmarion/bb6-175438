From BusyCoq Require BB62 Helper Individual62.
From L3 Require lin3b2_rle lin3d28_dd lin3d31_child lin3e0_fastphi lin3e105_skel lin3e108_l1 lin3e108_l1s lin3e111_int lin3e111_marg lin3e12_ret lin3e17_val lin3e20_zone lin3e331_unit lin3e35_kap lin3e707_cost lin3e707_token lin3e707_train lin3e709_body lin3e709_render lin3e709_stage lin3e709_walk lin3e714_reserve lin3e93_sweep lin3f10_body lin3f10_cycle lin3f10_guard lin3f10_stage lin3f13_dead lin3h96_walk lin3i03_meter lin3v21_tight.
From Coq Require Import List Arith Lia ZArith NArith.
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
From L3 Require lin3e24_law lin3e0_fastphi lin3e51_sweepv lin3e9_inv lin3e20_den lin3f14_child lin3xe0_num.
From L3 Require Import lin3e111_marg lin3v21_walk lin3e37_lean lin3f10_train lin3k_phi lin3b1_jump lin3e92_inv lin3e83_law lin3xd2_trunc lin3xe0_step lin3xe0_trail lin3xe0_walk lin3xv3_ltr lin3xv3_lstep lin3xv8_ftr lin3xv8_fstep.
From L3 Require lin3xv8_fwalk.
Import ListNotations.
From L3 Require Import lin3e216_room lin3e216_room lin3f11_walk lin3xt6_core lin3e51_wakef lin3e136_foldv lin3e731_render lin3e37_lean lin3e213_train lin3e223_place.
From L3 Require lin3xu6_core lin3xw6_walk lin3xw6_site lin3xw6_read lin3f79_base lin3xv3_num lin3f15_child lin3e51_wakef lin3e126_foldz lin3e17_law lin3f14_frozen lin3v16_word lin3f14_child lin3e714_train lin3e136_foldv lin3f01_enter lin3xv8_fwalk.
(* lin3ya9_fread: THE REGISTER READING OF A LATE OR NESTED LATE CROSSFOUR TRAIL FOR EITHER HEAD DIGIT x (x = 1 pinch, fold, line: lin3xw6_read.nest_four_readM; x = 0 THE CHILD: new), any nesting depth m,
   route-free, in the bounded form StepB (so the child's exit statement can use it).
   fall_walkX : the walk over lin3xe0_trail.seriesL and the nested head;  short_v, short_e : the shorter train A read from KV / KE with either head digit;
   fall_four  : closing gap g, train A of PK-1-m markers with closing gap w, the older word with gap cr.  Exit K1, digit 1-x, residue 3, the SIZE OF THE LEAN CROSSFOUR EXIT for every m and x (lin3xu6_core.lean_four).
   Mentions the old base: margin, rOK. *)
Theorem fall_walkX x m r k n t u os T b0 bs Lf g R2 : x<=1 ->
 rOK r -> 3<=k -> lin3xe0_trail.seriesL k n t u os -> 1<=Lf -> S Lf<=PK k -> length bs+Lf+1=PK k+m ->
 Forall (broad k) ([Z.to_N (T-2)]++List.map (fun b=>(b-2)%N) (rev bs)) -> broad k (b0-2)%N -> rN (b0-2)%N=2 ->
 forall f q s,64<=q -> q+u*(PK k+3)+n+2+m+offX x f u<=lin3e707_train.ceiling k+t ->
 phaseX r k x f q s ->
 let b:=lastSide f u in
 exists d w obj len,
  StepB s obj len d /\ phaseX r k x b w d /\
  w+3+t=q+u*(PK k+3)+n+1+m+offX x f u /\
  den (runsL k os (lin3xv8_fstep.fallObjE k T (b0::bs) Lf g [] R2)) 0inf=
   obj (Dd *> [S0]^^(N.to_nat g) *> den R2 0inf).
Proof.
 intros X01 R0 K H L1 Lp1 Lb FB B0 Rs. induction H as [N|t u os m0 o H IH M N D];intros f q s Q C F b.
 - rewrite Nat.mul_1_l in C |- *. rewrite offX_one in *.
   assert (U:b=f) by (unfold b,lastSide;destruct f;reflexivity). rewrite U.
   assert (X:exists d,vtrain s (lin3xv8_fwalk.fallTrain T (b0::bs) Lf)=Some d /\ phaseX r k x f (q+length bs+3+Lf) d).
   { destruct f;cbn [phaseX] in *;[apply (lin3xv8_fwalk.fall_readE r k T b0 bs Lf KE x)|apply (lin3xv8_fwalk.fall_readE r k T b0 bs Lf K1 (1-x))];try assumption;try discriminate;lia. }
   destruct X as (d & V & A).
   exists d,(q+length bs+3+Lf). do 2 eexists. split;[exact (trainB _ _ _ V)|].
   split;[exact A|]. split;[lia|]. cbn [runsL]. exact (lin3xv8_fwalk.fall_denE k T (b0::bs) Lf g R2 L1).
 - rewrite Nat.mul_succ_l in C |- *.
   destruct (lin3xe0_walk.lateL_bound _ _ _ _ _ H) as (Bd & U1).
   pose proof (offX_step x f u U1) as OS.
   assert (G3:1<=gainX x f<=3) by (destruct x;cbn [gainX];[unfold gainM;destruct f;lia|lia]).
   assert (O1:offX x (negb f) u<=2) by (destruct x;cbn [offX];[unfold offM;destruct (Nat.even u),(negb f);lia|lia]).
   assert (Ub:PK k+3<=u*(PK k+3)) by (rewrite <-(Nat.mul_1_l (PK k+3)) at 1;apply Nat.mul_le_mono_r;exact U1).
   destruct (whole_readX r k t m0 o x f q s X01 R0 K Q ltac:(lia) N D F) as (a & d & E & V & A).
   set (q1:=q+PK k+(t-m0)+gainX x f) in *.
   destruct (IH (negb f) q1 d ltac:(unfold q1;lia) ltac:(unfold q1;lia) A)
     as (e & w & obj & len & L & Uu & I & Eq).
   unfold b. rewrite nextSide.
   pose proof (StepB_trans _ _ _ _ _ _ _ (wordB _ _ _ _ E) (StepB_trans _ _ _ _ _ _ _ (trainB _ _ _ V) L)) as P.
   exists e,w. do 2 eexists. split;[exact P|].
   split;[exact Uu|]. split;[unfold q1 in I;lia|].
   rewrite (render_word _ _ _ _ _ _ _ K D),Eq,markers. reflexivity.
Qed.
Theorem short_v r k h p q g Y s :
 rOK r -> rOK (r+1) -> 3<=k -> 64<=q -> P0K k<p<=PK k -> q+PK k+1<=lin3e707_train.ceiling k ->
 (64<=Y)%Z -> (r*(r+1)*(256*Y)<=2*p4 (q+(p-1)))%Z ->
 (BQ (q+(p-1))<=Z.of_N g<=64*Y)%Z -> snugR r k KV h q 2 s ->
 exists d,vobj s (lin3e51_sweepv.OA (dtsN p) g)=Some d /\
 margin (r+1) Y KV h (q+p+2) (rN g) d.
Proof.
 intros R0 R1 K Q P C Y0 Lf (Lo & Hi) F.
 destruct (large_scale k K) as (P1 & A & B).
 assert (X0:(0<=p4 (PK k))%Z) by lia.
 destruct p as [|x];[lia|].
 pose proof (small_cost (P0K k) q ltac:(lia) ltac:(unfold lin3e707_train.ceiling in C;lia)) as Sc.
 pose proof (inner_gap k x ltac:(lia)) as (G1 & G2).
 replace (S x-1) with x in * by lia.
 cbn [vobj]. cbn [dtsN vtrain].
 destruct (rejoin_two r (p4 (PK k)) h q s _ ltac:(unfold rOK in R0;lia) ltac:(lia) ltac:(lia) ltac:(lia)
   F ltac:(exact (Z.le_trans _ _ _ Sc G1)) ltac:(lia)) as (a & E & Fa).
 rewrite E.
 assert (R2:rN (6*LpF x)=2) by apply lin3e111_int.six_res.
 rewrite R2 in Fa.
 destruct (units_any r k KE h q 2 a x R0 K ltac:(discriminate) ltac:(lia) Q ltac:(left;reflexivity) Fa)
   as (c & Ec & Gc).
 rewrite Ec.
 pose proof (lift_reserve r _ Y _ _ _ _ _ ltac:(unfold rOK in R0;lia) X0 ltac:(lia) Lf Gc) as G3.
 replace (q+S x+2) with (3+(q+x)) by lia.
 apply (end_r (r+1)%Z) with (k:=KE) (h:=h) (q:=q+x);try assumption;try discriminate;try lia;reflexivity.
Qed.
Theorem short_e r k h p q g Y s :
 rOK r -> rOK (r+1) -> 3<=k -> 64<=q -> 1<=p<=PK k ->
 (64<=Y)%Z -> (r*(r+1)*(256*Y)<=2*p4 (q+p))%Z ->
 (BQ (q+p)<=Z.of_N g<=64*Y)%Z -> snugR r k KE h q 2 s ->
 exists d,vobj s (lin3e51_sweepv.OA (dtsN p) g)=Some d /\
 margin (r+1) Y KV h (q+p+3) (rN g) d.
Proof.
 intros R0 R1 K Q P Y0 Lf (Lo & Hi) F.
 destruct (large_scale k K) as (P1 & A & B).
 assert (X0:(0<=p4 (PK k))%Z) by lia.
 cbn [vobj].
 destruct (units_any r k KE h q 2 s p R0 K ltac:(discriminate) P Q ltac:(left;reflexivity) F)
   as (c & Ec & Gc).
 rewrite Ec.
 pose proof (lift_reserve r _ Y _ _ _ _ _ ltac:(unfold rOK in R0;lia) X0 ltac:(lia) Lf Gc) as G3.
 replace (q+p+3) with (3+(q+p)) by lia.
 apply (end_r (r+1)%Z) with (k:=KE) (h:=h) (q:=q+p);try assumption;try discriminate;try lia;reflexivity.
Qed.
Lemma objB s gs y d : lin3e93_sweep.vobj s (lin3e51_sweepv.OA gs y)=Some d -> StepB s (lin3e51_sweepv.objsV [lin3e51_sweepv.OA gs y]) (lin3e107_cfold.olen [lin3e51_sweepv.OA gs y]) d.
Proof. intro E. split;[exact (fullM_motion _ _ _ _ E)|exact (lin3f79_base.full_motionL _ _ _ _ E)]. Qed.
Theorem fall_four m x r k f w0 nt sd u os T b0 bs Lf g w cr Rr d0 : let p:=2*PK k+3 in
 x<=1 -> (x=0 -> f=false) -> rOK r -> rOK (r+1) ->
 7<=k -> 1<=sd<=8 -> lin3xe0_trail.seriesL k nt sd u os -> 4<=u<=P0K k -> nt<=P0K k -> 64<=w0<=3*PK k+20 ->
 Forall (broad k) ([Z.to_N (T-2)]++List.map (fun b=>(b-2)%N) (rev bs)) -> broad k (b0-2)%N -> rN (b0-2)%N=2 ->
 1<=Lf -> S Lf<=PK k -> length bs+Lf+1=PK k+m -> m<=P0K k ->
 (p4 (P0K k)<=Z.of_N g<=64*p4 (PK k))%Z -> rN g=2 ->
 lin3xv3_num.gapSizeR k w -> lin3f15_child.rearPrice k cr -> rN (N.of_nat cr-lin3e51_wakef.bneed p)=3 ->
 phaseX r k x f w0 d0 ->
 exists q obj len e,StepB d0 obj len e /\ q+sd=w0+u*(PK k+3)+nt+3*PK k+8 /\
  margin (r+1) (p4 (upperP k)) K1 (1-x) q 3 e /\
  den (runsL k os (lin3xv8_fstep.fallObjE k T (b0::bs) Lf g [] (lin3xw6_site.shortTrainN k (S m) w (lin3f01_enter.olderRuns k cr Rr)))) 0inf=obj (den Rr 0inf).
Proof.
 intros p X01 Xf R0 R1 K7 Sd Ser (U4 & Ub) Tb (W0l & W0h) FB B0 Rs L1 Lp1 Lb Mb (G1 & G2) Gr ((Wlo & Whi) & Wm) (Bc & Clo & Chi) RN D1.
 assert (K:3<=k) by lia. fold p in Bc,Clo,Chi.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia. }
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (O2:offX x f u<=2) by (destruct x;cbn [offX];[unfold offM;destruct (Nat.even u),f;lia|lia]).
 assert (C:w0+u*(PK k+3)+nt+2+m+offX x f u<=lin3e707_train.ceiling k+sd) by (rewrite Cl;lia).
 destruct (fall_walkX x m r k nt _ u os T b0 bs Lf g (lin3xw6_site.shortTrainN k (S m) w (lin3f01_enter.olderRuns k cr Rr)) X01 R0 K Ser L1 Lp1 Lb FB B0 Rs f w0 d0
   ltac:(lia) ltac:(lia) D1) as (d1 & w1 & obj & len & Step & Lv & I & Eq).
 set (b:=lastSide f u) in *.
 assert (Os:offX x f u+lin3xu6_core.sideS x b+x=2).
 { destruct x as [|[|x]];[|reflexivity|exfalso;clear -X01;lia]. pose proof (Xf eq_refl) as Ef. unfold b,lastSide. rewrite Ef. cbn [offX lin3xu6_core.sideS]. unfold offM. destruct (Nat.even u);reflexivity. }
 assert (W1:w1+sd+2=w0+u*(PK k+3)+nt+m+offX x f u) by lia. clear I.
 assert (C2:w1+2*PK k+8<=lin3e707_train.ceiling k) by (rewrite Cl;lia).
 assert (Bm:forall x,x<=w1+2*PK k+7 -> (BQ x<=p4 (P0K k))%Z).
 { intros y Hy. apply small_cost;[lia|]. unfold lin3e707_train.ceiling in C2. lia. }
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
 { apply compare_p4. unfold upperP,Pnx. lia. }
 assert (Y64:(64<=p4 (upperP k))%Z) by lia.
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (AA:(p4 (PK k)<=p4 (PK k)*p4 (PK k))%Z) by (apply Z.le_mul_diag_r;lia).
 assert (Wn:(p4 (P0K k)<=Z.of_nat w<=64*p4 (upperP k))%Z) by lia.
 assert (Wr:rN (N.of_nat w)=3).
 { unfold lin3e105_skel.rN. assert (X:Z.of_N (N.of_nat w mod 4)=3%Z) by (rewrite N2Z.inj_mod,nat_N_Z;exact Wm). clear -X. lia. }
 assert (FV:forall a,snugR r k KV x (3+w1) 2 a -> exists e,vobj a (lin3e51_sweepv.OA (dtsN (PK k-S m)) (N.of_nat w))=Some e /\ margin (r+1) (p4 (upperP k)) KV x (w1+PK k+4-m) (rN (N.of_nat w)) e).
 { intros a Ma. destruct (short_v r k x (PK k-S m) (3+w1) (N.of_nat w) (p4 (upperP k)) a R0 R1 K ltac:(lia) ltac:(lia) ltac:(lia) Y64
     (lin3f14_child.lift_ok r (upperP k) (3+w1+(PK k-S m-1)) R0 ltac:(unfold upperP,Pnx;lia))
     ltac:(rewrite nat_N_Z;pose proof (Bm (3+w1+(PK k-S m-1)) ltac:(lia));lia) Ma) as (e & V & Me).
   exists e. split;[exact V|]. replace (w1+PK k+4-m) with (3+w1+(PK k-S m)+2) by lia. exact Me. }
 assert (FE:forall a y,2+w1<=y<=3+w1 -> snugR r k KE x y 2 a -> exists e,vobj a (lin3e51_sweepv.OA (dtsN (PK k-S m)) (N.of_nat w))=Some e /\ margin (r+1) (p4 (upperP k)) KV x (y+PK k+2-m) (rN (N.of_nat w)) e).
 { intros a y Hy Ma. destruct (short_e r k x (PK k-S m) y (N.of_nat w) (p4 (upperP k)) a R0 R1 K ltac:(lia) ltac:(lia) Y64
     (lin3f14_child.lift_ok r (upperP k) (y+(PK k-S m)) R0 ltac:(unfold upperP,Pnx;lia))
     ltac:(rewrite nat_N_Z;pose proof (Bm (y+(PK k-S m)) ltac:(lia));lia) Ma) as (e & V & Me).
   exists e. split;[exact V|]. replace (y+PK k+2-m) with (y+(PK k-S m)+3) by lia. exact Me. }
 pose proof (Bm w1 ltac:(lia)) as Bw.
 set (qd:=w1+PK k+4-m+lin3xu6_core.sideS x b) in *.
 assert (Fin:exists e1 e,vend d1 true g=Some e1 /\ vobj e1 (lin3e51_sweepv.OA (dtsN (PK k-S m)) (N.of_nat w))=Some e /\
   margin (r+1) (p4 (upperP k)) KV x qd (rN (N.of_nat w)) e).
 { unfold qd. destruct x as [|[|x]];[| |exfalso;clear -X01;lia];destruct b;cbn [phaseX lin3xu6_core.sideS Nat.sub] in *;unfold snugR in Lv.
   - destruct (end_r r (p4 (PK k)) KE 0 w1 d1 g KV 0 (3+w1) R0 ltac:(lia) ltac:(lia) ltac:(discriminate) Lv ltac:(lia) ltac:(lia) ltac:(rewrite Gr;reflexivity)) as (e1 & V1 & M1).
     rewrite Gr in M1. destruct (FV e1 M1) as (e & V & Me). exists e1,e. split;[exact V1|]. split;[exact V|]. rewrite Nat.add_0_r. exact Me.
   - destruct (end_r r (p4 (PK k)) K1 1 w1 d1 g KE 0 (3+w1) R0 ltac:(lia) ltac:(lia) ltac:(discriminate) Lv ltac:(lia) ltac:(lia) ltac:(rewrite Gr;reflexivity)) as (e1 & V1 & M1).
     rewrite Gr in M1. destruct (FE e1 (3+w1) ltac:(lia) M1) as (e & V & Me). exists e1,e. split;[exact V1|]. split;[exact V|]. replace (w1+PK k+4-m+1) with (3+w1+PK k+2-m) by lia. exact Me.
   - destruct (end_r r (p4 (PK k)) KE 1 w1 d1 g KV 1 (3+w1) R0 ltac:(lia) ltac:(lia) ltac:(discriminate) Lv ltac:(lia) ltac:(lia) ltac:(rewrite Gr;reflexivity)) as (e1 & V1 & M1).
     rewrite Gr in M1. destruct (FV e1 M1) as (e & V & Me). exists e1,e. split;[exact V1|]. split;[exact V|]. rewrite Nat.add_0_r. exact Me.
   - destruct (end_r r (p4 (PK k)) K1 0 w1 d1 g KE 1 (2+w1) R0 ltac:(lia) ltac:(lia) ltac:(discriminate) Lv ltac:(lia) ltac:(lia) ltac:(rewrite Gr;reflexivity)) as (e1 & V1 & M1).
     rewrite Gr in M1. destruct (FE e1 (2+w1) ltac:(lia) M1) as (e & V & Me). exists e1,e. split;[exact V1|]. split;[exact V|]. replace (w1+PK k+4-m+0) with (2+w1+PK k+2-m) by lia. exact Me. }
 destruct Fin as (e1 & e & V1 & V & M). rewrite Wr in M. clear FV FE.
 assert (Sb:lin3xu6_core.sideS x b<=1) by (destruct x,b;cbn;lia).
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Sq2:((4*(4*PK k+8)+16)*(4*(4*PK k+8)+16)=1024*(P0K k*P0K k)+1024*(5*P0K k)+64*100)%nat) by (rewrite PKe;ring).
 assert (Lim:qd+p+1<=lin3e714_train.limit (upperP k)).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe,Sq2. unfold qd,p. clear -W1 Mu Tb Sq W0h Sd PKe Sb O2. lia. }
 assert (Q66:66<=qd) by (unfold qd;lia).
 assert (Bq:forall y,y<=qd+p+1 -> (lin3e111_marg.BQ y<=p4 (P0K k))%Z).
 { intros y Hy. apply small_cost;[lia|]. assert (Hz:y<=lin3e707_train.ceiling k) by (rewrite Cl;unfold qd,p in Hy;clear -Hy W1 Mu Tb Sq W0h Sd PKe Sb O2;lia). unfold lin3e707_train.ceiling in Hz. lia. }
 pose proof (lin3e17_law.LpN_Z p) as Lz. rewrite <-p4_eq,lin3e213_train.fourS in Lz.
 pose proof (compare_p4 (P0K k) p ltac:(unfold p;lia)) as Cp.
 pose proof (compare_p4 p (upperP k) ltac:(unfold p;lia)) as Cu.
 pose proof (Bq qd ltac:(lia)) as Q0. pose proof (Bq (qd-1+p) ltac:(lia)) as Q1. pose proof (Bq (qd+p) ltac:(lia)) as Q2. pose proof (Bq (qd+p+1) ltac:(lia)) as Q3.
 assert (Wd:exists e2 q2,vitemV e (Bword (PK k) (N.of_nat cr))=Some e2 /\ q2=qd+p+1+x /\ margin (r+1) (p4 (upperP k)) K1 (1-x) q2 3 e2).
 { destruct x as [|[|x]];[| |exfalso;clear -X01;lia];cbn [Nat.sub].
   - destruct (lin3f14_frozen.frozen_word (r+1) (upperP k) (PK k) false qd e (N.of_nat cr) R1
       ltac:(lia) ltac:(fold p;unfold p;lia) Q66 ltac:(fold p;lia) ltac:(fold p;lia) ltac:(fold p;lia) Bc ltac:(fold p;lia) M) as (e2 & Ew & Mf).
     cbv zeta in Mf. fold p in Mf. rewrite RN in Mf. exists e2. eexists. split;[exact Ew|]. split;[|exact Mf]. lia.
   - destruct (lin3v16_word.frozen_dead (r+1) (upperP k) (PK k) false qd e (N.of_nat cr)
       R1 ltac:(lia) ltac:(fold p;unfold p;lia) Q66 ltac:(fold p;lia)
       ltac:(fold p;lia) ltac:(fold p;lia) Bc ltac:(fold p;lia) ltac:(fold p;lia) M) as (e2 & Ew & Mf).
     cbv zeta in Mf. fold p in Mf. rewrite RN in Mf. exists e2. eexists. split;[exact Ew|]. split;[|exact Mf]. lia. }
 destruct Wd as (e2 & q2 & Ew & Eq2 & Mf).
 pose proof (StepB_trans _ _ _ _ _ _ _ Step (StepB_trans _ _ _ _ _ _ _ (endB _ _ _ V1) (StepB_trans _ _ _ _ _ _ _ (objB _ _ _ _ V) (itemB _ _ _ Ew)))) as Run.
 exists q2. do 2 eexists. exists e2. split;[exact Run|]. split;[unfold qd,p in *;lia|]. split;[exact Mf|].
 rewrite Eq,lin3xw6_read.shortN_den,lin3f15_child.older_item. reflexivity.
Qed.
