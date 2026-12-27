(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper.
From L3 Require Import b2_to_e25_far2 c6_to_m1_ucert d0_to_e12_ret d28_to_d44_partial d44_to_e24_end_p1 e103_to_xv8_ftr e105_to_e107_skel
 e105_to_e707_train e111_to_e612_bound e126_to_e402_gate e12_to_e17_bval e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e200_to_i39_walk
 e202_to_i05_turn e20_to_ex5_tie e331_pack_to_pack e33_to_e115_p10 e448_to_f23_slots e477_to_f03_head e51_to_e93_frz e708_to_e709_stage
 e708_to_x04_series e714_to_x04_gap e741_to_v11_wordall e83_to_e89_tokj e84_to_e714_step e84_to_zq_form e89_to_e701_range e93_to_e612_life
 f11_to_f80_f12_child f14_to_v16_word f15_to_w59_price v16_to_xt6_lser xe0_to_xw6b_land xj2_to_xu6_route xu9_to_xw6_site xv3_to_ya5_walk
 xw6_read_to_read.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3ya9_fread.
(* The register reading of a late or nested late CrossFour trail for either head digit x (x = 1 pinch, fold, line; x = 0 the child), any nesting depth m,
   for every route, in the bounded form StepB (so the child's exit statement can use it).
   fall_walkX : the walk over lin3xe0_trail.seriesL and the nested head. fall_four : closing gap g, train A of PK-1-m markers with closing gap w, the
   older word with gap cr. Exit K1, digit 1-x, residue 3, the size of the lean CrossFour exit for every m and x (lin3xu6_core.lean_four). *)
Import lin3b2_rle lin3d28_dd lin3e17_val lin3e0_fastphi lin3e108_l1s lin3e35_kap lin3e707_train lin3e709_render lin3e709_stage lin3e709_walk
 lin3e707_token lin3e707_cost lin3e108_l1 lin3e12_ret lin3e20_zone lin3d31_child lin3v21_tight lin3e714_reserve lin3f10_guard lin3f10_body
 lin3f10_stage lin3f10_cycle lin3f13_dead lin3h96_walk lin3i03_meter lin3e709_body lin3e331_unit lin3e105_skel lin3e93_sweep lin3e111_marg
 lin3v21_walk lin3f10_train lin3k_phi lin3b1_jump lin3e92_inv lin3e83_law lin3xd2_trunc lin3xe0_step lin3xe0_trail lin3xe0_walk lin3xv8_ftr
 lin3xv8_fstep lin3e216_room lin3f11_walk lin3xt6_core lin3e51_wakef lin3e136_foldv lin3e731_render lin3e37_lean lin3e213_train lin3e223_place.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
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
   assert (G3:1<=gainX x f<=3) by (destruct x;cbn [gainX];[unfold gainM;destruct f;(clear; lia)|lia]).
   assert (O1:offX x (negb f) u<=2) by (destruct x;cbn [offX];[unfold offM;destruct (Nat.even u),(negb f);(clear; lia)|lia]).
   assert (Ub:PK k+3<=u*(PK k+3)) by (rewrite <-(Nat.mul_1_l (PK k+3)) at 1;apply Nat.mul_le_mono_r;exact U1).
   destruct (whole_readX r k t m0 o x f q s X01 R0 K Q ltac:(lia) N D F) as (a & d & E & V & A).
   set (q1:=q+PK k+(t-m0)+gainX x f) in *.
   destruct (IH (negb f) q1 d ltac:(unfold q1;(clear - G3 L1 Lp1 N Q;lia)) ltac:(unfold q1;(clear - C N OS;lia)) A)
     as (e & w & obj & len & L & Uu & I & Eq).
   unfold b. rewrite nextSide.
   pose proof (StepB_trans _ _ _ _ _ _ _ (wordB _ _ _ _ E) (StepB_trans _ _ _ _ _ _ _ (trainB _ _ _ V) L)) as P.
   exists e,w. do 2 eexists. split;[exact P|].
   split;[exact Uu|]. split;[unfold q1 in I;lia|].
   rewrite (render_word _ _ _ _ _ _ _ K D),Eq,markers. reflexivity.
Qed.
Lemma objB s gs y d : lin3e93_sweep.vobj s (lin3e51_sweepv.OA gs y)=Some d -> StepB s (lin3e51_sweepv.objsV [lin3e51_sweepv.OA gs y]) (lin3e107_cfold.olen [lin3e51_sweepv.OA gs y]) d.
Proof. intro E. split;[exact (fullM_motion _ _ _ _ E)|exact (lin3f79_base.full_motionL _ _ _ _ E)]. Qed.
Theorem fall_four m x r k f w0 nt sd u os T b0 bs Lf g w cr Rr d0 : let p:=2*PK k+3 in
 x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) ->
 6<=k -> 1<=sd<=8 -> lin3xe0_trail.seriesL k nt sd u os -> 4<=u<=P0K k -> nt<=P0K k -> 64<=w0<=3*PK k+20 ->
 Forall (broad k) ([Z.to_N (T-2)]++List.map (fun b=>(b-2)%N) (rev bs)) -> broad k (b0-2)%N -> rN (b0-2)%N=2 ->
 1<=Lf -> S Lf<=PK k -> length bs+Lf+1=PK k+m -> m<=P0K k ->
 (p4 (P0K k)<=Z.of_N g<=64*p4 (PK k))%Z -> rN g=2 ->
 lin3xv3_num.gapSizeR k w -> lin3f15_child.rearPrice k cr -> rN (N.of_nat cr-lin3e51_wakef.bneed p)=3 ->
 phaseX r k x f w0 d0 ->
 exists q obj len e,StepB d0 obj len e /\ q+sd=w0+u*(PK k+3)+nt+3*PK k+8 /\
  margin (r+1) (p4 (upperP k)) K1 (1-x) q 3 e /\
  den (runsL k os (lin3xv8_fstep.fallObjE k T (b0::bs) Lf g [] (lin3xw6_site.shortTrainN k (S m) w (lin3f01_enter.olderRuns k cr Rr)))) 0inf=obj (den Rr 0inf).
Proof.
 intros p X01 Xf R0 (R1 & Rc) K7 Sd Ser (U4 & Ub) Tb (W0l & W0h) FB B0 Rs L1 Lp1 Lb Mb (G1 & G2) Gr ((Wlo & Whi) & Wm) (Bc & Clo & Chi) RN D1.
 assert (K:3<=k) by (clear - K7;lia). fold p in Bc,Clo,Chi.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). clear - H;lia. }
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;(clear - Big; lia)).
 assert (O2:offX x f u<=2) by (destruct x;cbn [offX];[unfold offM;destruct (Nat.even u),f;(first [clear - Xf; lia | clear; lia | lia])|lia]).
 assert (C:w0+u*(PK k+3)+nt+2+m+offX x f u<=lin3e707_train.ceiling k+sd) by (rewrite Cl;(clear - Big Mb Mu O2 PKe Sd Tb W0h W0l; lia)).
 destruct (fall_walkX x m r k nt _ u os T b0 bs Lf g (lin3xw6_site.shortTrainN k (S m) w (lin3f01_enter.olderRuns k cr Rr)) X01 R0 K Ser L1 Lp1 Lb FB B0 Rs f w0 d0
   ltac:((clear - W0l; lia)) ltac:(lia) D1) as (d1 & w1 & obj & len & Step & Lv & I & Eq).
 set (b:=lastSide f u) in *.
 assert (Os:offX x f u+lin3xu6_core.sideS x b+x=2).
 { destruct x as [|[|x]];[|reflexivity|exfalso;clear -X01;lia]. pose proof (Xf eq_refl) as Ef. unfold b,lastSide. rewrite Ef. cbn [offX lin3xu6_core.sideS]. unfold offM. destruct (Nat.even u);reflexivity. }
 assert (W1:w1+sd+2=w0+u*(PK k+3)+nt+m+offX x f u) by (clear - I; lia). clear I.
 assert (C2:w1+2*PK k+8<=lin3e707_train.ceiling k) by (rewrite Cl;(clear - Big Mb Mu O2 PKe Sd Tb W0h W0l W1; lia)).
 assert (Bm:forall x,x<=w1+2*PK k+7 -> (BQ x<=p4 (P0K k))%Z).
 { intros y Hy. apply small_cost;[lia|]. unfold lin3e707_train.ceiling in C2. clear - C2 Hy;lia. }
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
 { apply compare_p4. unfold upperP,Pnx. lia. }
 assert (Y64:(64<=p4 (upperP k))%Z) by (clear - B1 B2 Clo Up p;lia).
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (AA:(p4 (PK k)<=p4 (PK k)*p4 (PK k))%Z) by (apply Z.le_mul_diag_r;(clear - B1 B2; lia)).
 assert (Wn:(p4 (P0K k)<=Z.of_nat w<=64*p4 (upperP k))%Z) by lia.
 assert (Wr:rN (N.of_nat w)=3).
 { unfold lin3e105_skel.rN. assert (X:Z.of_N (N.of_nat w mod 4)=3%Z) by (rewrite N2Z.inj_mod,nat_N_Z;exact Wm). clear -X. lia. }
 assert (FV:forall a,snugR r k KV x (3+w1) 2 a -> exists e,vobj a (lin3e51_sweepv.OA (dtsN (PK k-S m)) (N.of_nat w))=Some e /\ margin (r+1) (p4 (upperP k)) KV x (w1+PK k+4-m) (rN (N.of_nat w)) e).
 { intros a Ma. destruct (lin3xe0_walk.short_v r k x (PK k-S m) (3+w1) (N.of_nat w) (p4 (upperP k)) a R0 R1 K ltac:(clear - Big PKe Sd U4 W0l W1;lia) ltac:((clear - Big Clo Mb PKe Y64 p; lia)) ltac:((clear - Big Cl Mb Mu O2 PKe Sd Tb W0h W0l W1; lia)) Y64
     (lin3f14_child.lift_ok r (upperP k) (3+w1+(PK k-S m-1)) R0 ltac:(unfold upperP,Pnx;(clear - Big Mu4 PKe Rc Sd U4 W0l W1;lia)))
     ltac:(rewrite nat_N_Z;pose proof (Bm (3+w1+(PK k-S m-1)) ltac:((clear - Big PKe; lia)));(clear - AA B1 B2 Clo H Wlo Wm Wn Y64 p;lia)) Ma) as (e & V & Me).
   exists e. split;[exact V|]. replace (w1+PK k+4-m) with (3+w1+(PK k-S m)+2) by (clear - Big Clo Mb PKe Sd U4 W0h W0l W1 Y64 p; lia). exact Me. }
 assert (FE:forall a y,2+w1<=y<=3+w1 -> snugR r k KE x y 2 a -> exists e,vobj a (lin3e51_sweepv.OA (dtsN (PK k-S m)) (N.of_nat w))=Some e /\ margin (r+1) (p4 (upperP k)) KV x (y+PK k+2-m) (rN (N.of_nat w)) e).
 { intros a y Hy Ma. destruct (lin3xe0_walk.short_e r k x (PK k-S m) y (N.of_nat w) (p4 (upperP k)) a R0 R1 K ltac:(clear - Big Hy PKe Sd U4 W0l W1;lia) ltac:((clear - AA B1 B2 Big Clo Mb PKe Whi Wlo Wm p; lia)) Y64
     (lin3f14_child.lift_ok r (upperP k) (y+(PK k-S m)) R0 ltac:(unfold upperP,Pnx;(clear - Big Hy Mu4 PKe Rc Sd U4 W0l W1;lia)))
     ltac:(rewrite nat_N_Z;pose proof (Bm (y+(PK k-S m)) ltac:(clear - Big Hy PKe;lia));(clear - AA B1 B2 H Wlo Wm Wn;lia)) Ma) as (e & V & Me).
   exists e. split;[exact V|]. replace (y+PK k+2-m) with (y+(PK k-S m)+3) by (clear - AA B1 B2 Big Clo Hy Mb PKe Sd U4 W0h W0l W1 Whi Wlo Wm p; lia). exact Me. }
 pose proof (Bm w1 ltac:(clear - Big PKe;lia)) as Bw.
 set (qd:=w1+PK k+4-m+lin3xu6_core.sideS x b) in *.
 assert (Fin:exists e1 e,vend d1 true g=Some e1 /\ vobj e1 (lin3e51_sweepv.OA (dtsN (PK k-S m)) (N.of_nat w))=Some e /\
   margin (r+1) (p4 (upperP k)) KV x qd (rN (N.of_nat w)) e).
 { unfold qd. destruct x as [|[|x]];[| |exfalso;clear -X01;lia];destruct b;cbn [phaseX lin3xu6_core.sideS Nat.sub] in *;unfold snugR in Lv.
   - destruct (end_r r (p4 (PK k)) KE 0 w1 d1 g KV 0 (3+w1) R0 ltac:((clear - AA B1 B2 Big Clo Os PKe Sd U4 W0h W0l W1 Whi Wlo Wm p; lia)) ltac:((clear - Big Os PKe Sd U4 W0h W0l W1; lia)) ltac:(discriminate) Lv ltac:((clear - Big Bw Clo G1 Os PKe Sd U4 W0h W0l W1 Y64 p; lia)) ltac:(clear - G2;lia) ltac:(rewrite Gr;reflexivity)) as (e1 & V1 & M1).
     rewrite Gr in M1. destruct (FV e1 M1) as (e & V & Me). exists e1,e. split;[exact V1|]. split;[exact V|]. rewrite Nat.add_0_r. exact Me.
   - destruct (end_r r (p4 (PK k)) K1 1 w1 d1 g KE 0 (3+w1) R0 ltac:((clear - AA B1 B2 Big Clo Os PKe Sd U4 W0h W0l W1 Whi Wlo Wm p; lia)) ltac:((clear - Big Os PKe Sd U4 W0h W0l W1; lia)) ltac:(discriminate) Lv ltac:((clear - Big Bw Clo G1 Os PKe Sd U4 W0h W0l W1 Y64 p; lia)) ltac:(clear - G2;lia) ltac:(rewrite Gr;reflexivity)) as (e1 & V1 & M1).
     rewrite Gr in M1. destruct (FE e1 (3+w1) ltac:(lia) M1) as (e & V & Me). exists e1,e. split;[exact V1|]. split;[exact V|]. replace (w1+PK k+4-m+1) with (3+w1+PK k+2-m) by (clear - Big Clo Os PKe Sd U4 W0h W0l W1 Y64 p; lia). exact Me.
   - destruct (end_r r (p4 (PK k)) KE 1 w1 d1 g KV 1 (3+w1) R0 ltac:((clear - AA B1 B2 Big Clo Os PKe Sd U4 W0h W0l W1 Whi Wlo Wm p; lia)) ltac:((clear - Big Os PKe Sd U4 W0h W0l W1; lia)) ltac:(discriminate) Lv ltac:((clear - Big Bw Clo G1 Os PKe Sd U4 W0h W0l W1 Y64 p; lia)) ltac:(lia) ltac:(rewrite Gr;reflexivity)) as (e1 & V1 & M1).
     rewrite Gr in M1. destruct (FV e1 M1) as (e & V & Me). exists e1,e. split;[exact V1|]. split;[exact V|]. rewrite Nat.add_0_r. exact Me.
   - destruct (end_r r (p4 (PK k)) K1 0 w1 d1 g KE 1 (2+w1) R0 ltac:((clear - AA B1 B2 Big Clo Os PKe Sd U4 W0h W0l W1 Whi Wlo Wm p; lia)) ltac:((clear - Big Os PKe Sd U4 W0h W0l W1; lia)) ltac:(discriminate) Lv ltac:((clear - Big Bw Clo G1 Os PKe Sd U4 W0h W0l W1 Y64 p; lia)) ltac:(clear - G2;lia) ltac:(rewrite Gr;reflexivity)) as (e1 & V1 & M1).
     rewrite Gr in M1. destruct (FE e1 (2+w1) ltac:(lia) M1) as (e & V & Me). exists e1,e. split;[exact V1|]. split;[exact V|]. replace (w1+PK k+4-m+0) with (2+w1+PK k+2-m) by (clear - Big Clo Os PKe Sd U4 W0h W0l W1 Y64 p; lia). exact Me. }
 destruct Fin as (e1 & e & V1 & V & M). rewrite Wr in M. clear FV FE.
 assert (Sb:lin3xu6_core.sideS x b<=1) by (destruct x,b;cbn;(clear; lia)).
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Sq2:((4*(4*PK k+8)+16)*(4*(4*PK k+8)+16)=1024*(P0K k*P0K k)+1024*(5*P0K k)+64*100)%nat) by (rewrite PKe;clear;lia).
 assert (Lim:qd+p+1<=lin3e714_train.limit (upperP k)).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe,Sq2. unfold qd,p. clear -W1 Mu Tb Sq W0h Sd PKe Sb O2. lia. }
 assert (Q66:66<=qd) by (unfold qd;(clear - Big Os PKe Sb Sd U4 UPe W0l W1 X01 b; lia)).
 assert (Bq:forall y,y<=qd+p+1 -> (lin3e111_marg.BQ y<=p4 (P0K k))%Z).
 { intros y Hy. apply small_cost;[(clear - Big; lia)|]. assert (Hz:y<=lin3e707_train.ceiling k) by (rewrite Cl;unfold qd,p in Hy;clear -Hy W1 Mu Tb Sq W0h Sd PKe Sb O2;lia). unfold lin3e707_train.ceiling in Hz. (clear - Hz; lia). }
 pose proof (lin3e17_law.LpN_Z p) as Lz. rewrite <-p4_eq,lin3e213_train.fourS in Lz.
 pose proof (compare_p4 (P0K k) p ltac:(unfold p;(clear - Big PKe; lia))) as Cp.
 pose proof (compare_p4 p (upperP k) ltac:(unfold p;(clear - Big PKe UPe; lia))) as Cu.
 pose proof (Bq qd ltac:((clear - p qd; lia))) as Q0. pose proof (Bq (qd-1+p) ltac:((clear - Q66 p qd; lia))) as Q1. pose proof (Bq (qd+p) ltac:((clear - p qd; lia))) as Q2. pose proof (Bq (qd+p+1) ltac:(clear - p qd;lia)) as Q3.
 assert (Wd:exists e2 q2,vitemV e (Bword (PK k) (N.of_nat cr))=Some e2 /\ q2=qd+p+1+x /\ margin (r+1) (p4 (upperP k)) K1 (1-x) q2 3 e2).
 { destruct x as [|[|x]];[| |exfalso;clear -X01;lia];cbn [Nat.sub].
   - destruct (lin3f14_frozen.frozen_word (r+1) (upperP k) (PK k) false qd e (N.of_nat cr) R1
       ltac:((clear - Big Os PKe Sb Sd U4 UPe W0h W0l W1 b; lia)) ltac:(fold p;unfold p;(clear - Big PKe UPe; lia)) Q66 ltac:(fold p;(clear - Lim p qd; lia)) ltac:(fold p;(clear - AA B1 B2 Big Clo Cp Lz Os PKe Q0 Sb Sd U4 W0h W0l W1 Whi Wlo Wm b p qd; lia)) ltac:(fold p;(clear - Big Cu Lz Os PKe Sb Sd U4 W0h W0l W1 Y64 b p; lia)) Bc ltac:(fold p;(clear - AA B1 B2 Big Chi Clo Os PKe Q1 Sb Sd U4 W0h W0l W1 Whi Wlo Wm b p qd; lia)) M) as (e2 & Ew & Mf).
     cbv zeta in Mf. fold p in Mf. rewrite RN in Mf. exists e2. eexists. split;[exact Ew|]. split;[|exact Mf]. (clear - Q66 p qd; lia).
   - destruct (lin3v16_word.frozen_dead (r+1) (upperP k) (PK k) false qd e (N.of_nat cr)
       R1 ltac:((clear - Big PKe Sd U4 UPe W0h W0l W1; lia)) ltac:(fold p;unfold p;(clear - Big PKe UPe; lia)) Q66 ltac:(fold p;lia)
       ltac:(fold p;(clear - AA B1 B2 Big Clo Cp Lz PKe Q0 Sd U4 W0h W0l W1 Whi Wlo Wm p qd; lia)) ltac:(fold p;(clear - Big Cu Lz PKe Sd U4 W0h W0l W1 Y64 p; lia)) Bc ltac:(fold p;(clear - AA B1 B2 Big Clo PKe Q2 Sd U4 W0h W0l W1 Whi Wlo Wm p qd; lia)) ltac:(fold p;(clear - AA B1 B2 Big Chi Clo PKe Q3 Sd U4 W0h W0l W1 Whi Wlo Wm p qd; lia)) M) as (e2 & Ew & Mf).
     cbv zeta in Mf. fold p in Mf. rewrite RN in Mf. exists e2. eexists. split;[exact Ew|]. split;[|exact Mf]. (clear - p qd; lia). }
 destruct Wd as (e2 & q2 & Ew & Eq2 & Mf).
 pose proof (StepB_trans _ _ _ _ _ _ _ Step (StepB_trans _ _ _ _ _ _ _ (endB _ _ _ V1) (StepB_trans _ _ _ _ _ _ _ (objB _ _ _ _ V) (itemB _ _ _ Ew)))) as Run.
 exists q2. do 2 eexists. exists e2. split;[exact Run|]. split;[unfold qd,p in *;(clear - Big Eq2 Os PKe Sb Sd U4 W0h W0l W1 X01 b; lia)|]. split;[exact Mf|].
 rewrite Eq,lin3xw6_read.shortN_den,lin3f15_child.older_item. reflexivity.
Qed.
End lin3ya9_fread.

Module lin3yb2_read.
(* The register reading of a late or nested late trail with anything behind the stop's gap: the shorter train A, the gap w, then any runs O (the stop's rear, an argument).
   fall_rear       : exit KV, digit x, residue 3, size q + sd + x = w0 + u(PK+3) + nt + PK + 4, any depth m, either head digit (x = 0 the child, x = 1 pinch, fold, line).  CrossTwo is O = the older rows.
   fall_four_again : lin3ya9_fread.fall_four, the same type, as the instance O = the older word: fall_rear and one frozen word. *)
Import lin3b2_rle lin3d28_dd lin3e17_val lin3e0_fastphi lin3e108_l1s lin3e35_kap lin3ya9_fread lin3e707_train lin3e709_render lin3e709_stage
 lin3e709_walk lin3e707_token lin3e707_cost lin3e108_l1 lin3e12_ret lin3e20_zone lin3d31_child lin3v21_tight lin3e714_reserve lin3f10_guard
 lin3f10_body lin3f10_stage lin3f10_cycle lin3f13_dead lin3h96_walk lin3i03_meter lin3e709_body lin3e331_unit lin3e105_skel lin3e93_sweep
 lin3e111_marg lin3v21_walk lin3f10_train lin3k_phi lin3b1_jump lin3e92_inv lin3e83_law lin3xd2_trunc lin3xe0_step lin3xe0_trail lin3xe0_walk
 lin3xv8_ftr lin3xv8_fstep lin3e216_room lin3f11_walk lin3xt6_core lin3e51_wakef lin3e136_foldv lin3e731_render lin3e37_lean lin3e213_train
 lin3e223_place.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Theorem fall_rear m x r k f w0 nt sd u os T b0 bs Lf g w (O:list lin3b2_rle.run) d0 :
 x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) ->
 6<=k -> 1<=sd<=8 -> lin3xe0_trail.seriesL k nt sd u os -> 4<=u<=P0K k -> nt<=P0K k -> 64<=w0<=3*PK k+20 ->
 Forall (broad k) ([Z.to_N (T-2)]++List.map (fun b=>(b-2)%N) (rev bs)) -> broad k (b0-2)%N -> rN (b0-2)%N=2 ->
 1<=Lf -> S Lf<=PK k -> length bs+Lf+1=PK k+m -> m<=P0K k ->
 (p4 (P0K k)<=Z.of_N g<=64*p4 (PK k))%Z -> rN g=2 ->
 lin3xv3_num.gapSizeR k w ->
 phaseX r k x f w0 d0 ->
 exists q obj len e,StepB d0 obj len e /\ q+sd+x=w0+u*(PK k+3)+nt+PK k+4 /\ 66<=q /\ q+2*PK k+4<=lin3e707_train.ceiling k /\
  margin (r+1) (p4 (upperP k)) KV x q 3 e /\
  den (runsL k os (lin3xv8_fstep.fallObjE k T (b0::bs) Lf g [] (lin3xw6_site.shortTrainN k (S m) w O))) 0inf=obj (den O 0inf).
Proof.
 intros X01 Xf R0 (R1 & Rc) K7 Sd Ser (U4 & Ub) Tb (W0l & W0h) FB B0 Rs L1 Lp1 Lb Mb (G1 & G2) Gr ((Wlo & Whi) & Wm) D1.
 assert (K:3<=k) by lia.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. clear;lia. }
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). (clear - H; lia). }
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (O2:offX x f u<=2) by (destruct x;cbn [offX];[unfold offM;destruct (Nat.even u),f;(first [clear - Xf; lia | clear; lia | lia])|(clear; lia)]).
 assert (C:w0+u*(PK k+3)+nt+2+m+offX x f u<=lin3e707_train.ceiling k+sd) by (rewrite Cl;(clear - Big Mb Mu O2 PKe Sd Tb W0h W0l;lia)).
 destruct (fall_walkX x m r k nt _ u os T b0 bs Lf g (lin3xw6_site.shortTrainN k (S m) w O) X01 R0 K Ser L1 Lp1 Lb FB B0 Rs f w0 d0
   ltac:(clear - W0l;lia) ltac:(clear - C;lia) D1) as (d1 & w1 & obj & len & Step & Lv & I & Eq).
 set (b:=lastSide f u) in *.
 assert (Os:offX x f u+lin3xu6_core.sideS x b+x=2).
 { destruct x as [|[|x]];[|reflexivity|exfalso;clear -X01;lia]. pose proof (Xf eq_refl) as Ef. unfold b,lastSide. rewrite Ef. cbn [offX lin3xu6_core.sideS]. unfold offM. destruct (Nat.even u);reflexivity. }
 assert (W1:w1+sd+2=w0+u*(PK k+3)+nt+m+offX x f u) by lia. clear I.
 assert (C2:w1+2*PK k+8<=lin3e707_train.ceiling k) by (rewrite Cl;lia).
 assert (Bm:forall x,x<=w1+2*PK k+7 -> (BQ x<=p4 (P0K k))%Z).
 { intros y Hy. apply small_cost;[lia|]. unfold lin3e707_train.ceiling in C2. clear - C2 Hy;lia. }
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
 { apply compare_p4. unfold upperP,Pnx. (clear - Big PKe; lia). }
 assert (Y64:(64<=p4 (upperP k))%Z) by lia.
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (AA:(p4 (PK k)<=p4 (PK k)*p4 (PK k))%Z) by (apply Z.le_mul_diag_r;(clear - B1 B2; lia)).
 assert (Wn:(p4 (P0K k)<=Z.of_nat w<=64*p4 (upperP k))%Z) by (clear - AA B1 B2 Whi Wlo Wm Y64;lia).
 assert (Wr:rN (N.of_nat w)=3).
 { unfold lin3e105_skel.rN. assert (X:Z.of_N (N.of_nat w mod 4)=3%Z) by (rewrite N2Z.inj_mod,nat_N_Z;exact Wm). clear -X. lia. }
 assert (FV:forall a,snugR r k KV x (3+w1) 2 a -> exists e,vobj a (lin3e51_sweepv.OA (dtsN (PK k-S m)) (N.of_nat w))=Some e /\ margin (r+1) (p4 (upperP k)) KV x (w1+PK k+4-m) (rN (N.of_nat w)) e).
 { intros a Ma. destruct (short_v r k x (PK k-S m) (3+w1) (N.of_nat w) (p4 (upperP k)) a R0 R1 K ltac:((clear - Sd U4 W0l W1; lia)) ltac:((clear - Mb PKe; lia)) ltac:((clear - Cl Mb Mu O2 PKe Tb W0h W1; lia)) Y64
     (lin3f14_child.lift_ok r (upperP k) (3+w1+(PK k-S m-1)) R0 ltac:(unfold upperP,Pnx;(clear - Big Mu4 PKe Rc Sd U4 W0l W1;lia)))
     ltac:(rewrite nat_N_Z;pose proof (Bm (3+w1+(PK k-S m-1)) ltac:((clear; lia)));(clear - H Wn; lia)) Ma) as (e & V & Me).
   exists e. split;[exact V|]. replace (w1+PK k+4-m) with (3+w1+(PK k-S m)+2) by (clear - Big Mb PKe Sd U4 W0h W0l W1; lia). exact Me. }
 assert (FE:forall a y,2+w1<=y<=3+w1 -> snugR r k KE x y 2 a -> exists e,vobj a (lin3e51_sweepv.OA (dtsN (PK k-S m)) (N.of_nat w))=Some e /\ margin (r+1) (p4 (upperP k)) KV x (y+PK k+2-m) (rN (N.of_nat w)) e).
 { intros a y Hy Ma. destruct (short_e r k x (PK k-S m) y (N.of_nat w) (p4 (upperP k)) a R0 R1 K ltac:((clear - Big Hy PKe Sd U4 W0l W1; lia)) ltac:((clear - Big Mb PKe; lia)) Y64
     (lin3f14_child.lift_ok r (upperP k) (y+(PK k-S m)) R0 ltac:(unfold upperP,Pnx;(clear - Big Hy Mu4 PKe Rc Sd U4 W0l W1;lia)))
     ltac:(rewrite nat_N_Z;pose proof (Bm (y+(PK k-S m)) ltac:((clear - Big Hy PKe; lia)));(clear - AA B1 B2 H Wlo Wm Wn; lia)) Ma) as (e & V & Me).
   exists e. split;[exact V|]. replace (y+PK k+2-m) with (y+(PK k-S m)+3) by (clear - Big Hy Mb PKe Sd U4 W0h W0l W1;lia). exact Me. }
 pose proof (Bm w1 ltac:(lia)) as Bw.
 set (qd:=w1+PK k+4-m+lin3xu6_core.sideS x b) in *.
 assert (Fin:exists e1 e,vend d1 true g=Some e1 /\ vobj e1 (lin3e51_sweepv.OA (dtsN (PK k-S m)) (N.of_nat w))=Some e /\
   margin (r+1) (p4 (upperP k)) KV x qd (rN (N.of_nat w)) e).
 { unfold qd. destruct x as [|[|x]];[| |exfalso;clear -X01;lia];destruct b;cbn [phaseX lin3xu6_core.sideS Nat.sub] in *;unfold snugR in Lv.
   - destruct (end_r r (p4 (PK k)) KE 0 w1 d1 g KV 0 (3+w1) R0 ltac:((clear - B1 B2 Big Os PKe Sd U4 W0h W0l W1; lia)) ltac:((clear - Big Os PKe Sd U4 W0h W0l W1; lia)) ltac:(discriminate) Lv ltac:((clear - Big Bw G1 Os PKe Sd U4 W0h W0l W1; lia)) ltac:((clear - G2; lia)) ltac:(rewrite Gr;reflexivity)) as (e1 & V1 & M1).
     rewrite Gr in M1. destruct (FV e1 M1) as (e & V & Me). exists e1,e. split;[exact V1|]. split;[exact V|]. rewrite Nat.add_0_r. exact Me.
   - destruct (end_r r (p4 (PK k)) K1 1 w1 d1 g KE 0 (3+w1) R0 ltac:((clear - B1 B2 Big Os PKe Sd U4 W0h W0l W1; lia)) ltac:((clear - Big Os PKe Sd U4 W0h W0l W1; lia)) ltac:(discriminate) Lv ltac:((clear - Big Bw G1 Os PKe Sd U4 W0h W0l W1; lia)) ltac:((clear - G2; lia)) ltac:(rewrite Gr;reflexivity)) as (e1 & V1 & M1).
     rewrite Gr in M1. destruct (FE e1 (3+w1) ltac:(clear;lia) M1) as (e & V & Me). exists e1,e. split;[exact V1|]. split;[exact V|]. replace (w1+PK k+4-m+1) with (3+w1+PK k+2-m) by (clear - Big Os PKe Sd U4 W0h W0l W1;lia). exact Me.
   - destruct (end_r r (p4 (PK k)) KE 1 w1 d1 g KV 1 (3+w1) R0 ltac:((clear - B1 B2 Big Os PKe Sd U4 W0h W0l W1; lia)) ltac:((clear - Big Os PKe Sd U4 W0h W0l W1; lia)) ltac:(discriminate) Lv ltac:((clear - Big Bw G1 Os PKe Sd U4 W0h W0l W1; lia)) ltac:((clear - G2; lia)) ltac:(rewrite Gr;reflexivity)) as (e1 & V1 & M1).
     rewrite Gr in M1. destruct (FV e1 M1) as (e & V & Me). exists e1,e. split;[exact V1|]. split;[exact V|]. rewrite Nat.add_0_r. exact Me.
   - destruct (end_r r (p4 (PK k)) K1 0 w1 d1 g KE 1 (2+w1) R0 ltac:((clear - B1 B2 Big Os PKe Sd U4 W0h W0l W1; lia)) ltac:((clear - Big Os PKe Sd U4 W0h W0l W1; lia)) ltac:(discriminate) Lv ltac:((clear - Big Bw G1 Os PKe Sd U4 W0h W0l W1; lia)) ltac:((clear - G2; lia)) ltac:(rewrite Gr;reflexivity)) as (e1 & V1 & M1).
     rewrite Gr in M1. destruct (FE e1 (2+w1) ltac:(clear;lia) M1) as (e & V & Me). exists e1,e. split;[exact V1|]. split;[exact V|]. replace (w1+PK k+4-m+0) with (2+w1+PK k+2-m) by (clear - Big Os PKe Sd U4 W0h W0l W1;lia). exact Me. }
 destruct Fin as (e1 & e & V1 & V & M). rewrite Wr in M. clear FV FE.
 assert (Sb:lin3xu6_core.sideS x b<=1) by (destruct x,b;cbn;(clear;lia)).
 pose proof (StepB_trans _ _ _ _ _ _ _ Step (StepB_trans _ _ _ _ _ _ _ (endB _ _ _ V1) (objB _ _ _ _ V))) as Run.
 exists qd. do 2 eexists. exists e. split;[exact Run|]. split;[unfold qd in *;(clear - Big Os PKe Sd U4 W0h W0l W1 b;lia)|]. split;[unfold qd;lia|]. split;[|split;[exact M|]].
 - rewrite Cl. unfold qd. clear -W1 Mu Tb Sq W0h Sd PKe Sb O2 Big. lia.
 - rewrite Eq,lin3xw6_read.shortN_den. reflexivity.
Qed.
Theorem fall_four_again m x r k f w0 nt sd u os T b0 bs Lf g w cr Rr d0 : let p:=2*PK k+3 in
 x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) ->
 6<=k -> 1<=sd<=8 -> lin3xe0_trail.seriesL k nt sd u os -> 4<=u<=P0K k -> nt<=P0K k -> 64<=w0<=3*PK k+20 ->
 Forall (broad k) ([Z.to_N (T-2)]++List.map (fun b=>(b-2)%N) (rev bs)) -> broad k (b0-2)%N -> rN (b0-2)%N=2 ->
 1<=Lf -> S Lf<=PK k -> length bs+Lf+1=PK k+m -> m<=P0K k ->
 (p4 (P0K k)<=Z.of_N g<=64*p4 (PK k))%Z -> rN g=2 ->
 lin3xv3_num.gapSizeR k w -> lin3f15_child.rearPrice k cr -> rN (N.of_nat cr-lin3e51_wakef.bneed p)=3 ->
 phaseX r k x f w0 d0 ->
 exists q obj len e,StepB d0 obj len e /\ q+sd=w0+u*(PK k+3)+nt+3*PK k+8 /\
  margin (r+1) (p4 (upperP k)) K1 (1-x) q 3 e /\
  den (runsL k os (lin3xv8_fstep.fallObjE k T (b0::bs) Lf g [] (lin3xw6_site.shortTrainN k (S m) w (lin3f01_enter.olderRuns k cr Rr)))) 0inf=obj (den Rr 0inf).
Proof.
 intros p X01 Xf R0 (R1 & Rc) K7 Sd Ser (U4 & Ub) Tb (W0l & W0h) FB B0 Rs L1 Lp1 Lb Mb G Gr Gs (Bc & Clo & Chi) RN D1.
 assert (K:3<=k) by lia. fold p in Bc,Clo,Chi.
 destruct (fall_rear m x r k f w0 nt sd u os T b0 bs Lf g w (lin3f01_enter.olderRuns k cr Rr) d0 X01 Xf R0 (conj R1 Rc) K7 Sd Ser (conj U4 Ub) Tb (conj W0l W0h) FB B0 Rs L1 Lp1 Lb Mb G Gr Gs D1) as (qd & obj & len & e & Step & Eqd & Q66 & Qc & M & Eq).
 assert (PKe:PK k=2*P0K k+2) by reflexivity. destruct (large_scale k K) as (Big & B1 & B2).
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256) by (unfold lin3e707_train.ceiling;rewrite Nat.pow_2_r;lia).
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z) by (apply compare_p4;unfold upperP,Pnx;lia).
 assert (Y64:(64<=p4 (upperP k))%Z) by lia. assert (AA:(p4 (PK k)<=p4 (PK k)*p4 (PK k))%Z) by (apply Z.le_mul_diag_r;lia).
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Sq2:((4*(4*PK k+8)+16)*(4*(4*PK k+8)+16)=1024*(P0K k*P0K k)+1024*(5*P0K k)+64*100)%nat) by (rewrite PKe;clear;lia).
 assert (Lim:qd+p+1<=lin3e714_train.limit (upperP k)).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe,Sq2. unfold p. clear -Qc Cl PKe. lia. }
 assert (Bq:forall y,y<=qd+p+1 -> (lin3e111_marg.BQ y<=p4 (P0K k))%Z).
 { intros y Hy. apply small_cost;[lia|]. assert (Hz:y<=lin3e707_train.ceiling k) by (unfold p in Hy;clear -Hy Qc;lia). unfold lin3e707_train.ceiling in Hz. lia. }
 pose proof (lin3e17_law.LpN_Z p) as Lz. rewrite <-p4_eq,lin3e213_train.fourS in Lz.
 pose proof (compare_p4 (P0K k) p ltac:(unfold p;lia)) as Cp.
 pose proof (compare_p4 p (upperP k) ltac:(unfold p;lia)) as Cu.
 pose proof (Bq qd ltac:(lia)) as Q0. pose proof (Bq (qd-1+p) ltac:(lia)) as Q1. pose proof (Bq (qd+p) ltac:(lia)) as Q2. pose proof (Bq (qd+p+1) ltac:(lia)) as Q3.
 assert (Wd:exists e2 q2,vitemV e (Bword (PK k) (N.of_nat cr))=Some e2 /\ q2=qd+p+1+x /\ margin (r+1) (p4 (upperP k)) K1 (1-x) q2 3 e2).
 { destruct x as [|[|x]];[| |exfalso;clear -X01;lia];cbn [Nat.sub].
   - destruct (lin3f14_frozen.frozen_word (r+1) (upperP k) (PK k) false qd e (N.of_nat cr) R1
       ltac:((clear - Big PKe UPe; lia)) ltac:(fold p;unfold p;(clear - Big PKe UPe; lia)) Q66 ltac:(fold p;(clear - Lim p; lia)) ltac:(fold p;(clear - B1 Clo Cp Lz Q0 Y64 p; lia)) ltac:(fold p;(clear - Cu Lz Y64 p; lia)) Bc ltac:(fold p;(clear - Chi Clo Cp Cu Q1 Y64 p; lia)) M) as (e2 & Ew & Mf).
     cbv zeta in Mf. fold p in Mf. rewrite RN in Mf. exists e2. eexists. split;[exact Ew|]. split;[|exact Mf]. lia.
   - destruct (lin3v16_word.frozen_dead (r+1) (upperP k) (PK k) false qd e (N.of_nat cr)
       R1 ltac:((clear - Big PKe UPe; lia)) ltac:(fold p;unfold p;(clear - Big PKe UPe; lia)) Q66 ltac:(fold p;(clear - Lim p; lia))
       ltac:(fold p;(clear - B1 Clo Cp Lz Q0 Y64 p; lia)) ltac:(fold p;(clear - Cu Lz Y64 p; lia)) Bc ltac:(fold p;(clear - Clo Cp Cu Q2 Y64 p; lia)) ltac:(fold p;(clear - Chi Clo Cp Cu Q3 Y64 p; lia)) M) as (e2 & Ew & Mf).
     cbv zeta in Mf. fold p in Mf. rewrite RN in Mf. exists e2. eexists. split;[exact Ew|]. split;[|exact Mf]. lia. }
 destruct Wd as (e2 & q2 & Ew & Eq2 & Mf).
 pose proof (StepB_trans _ _ _ _ _ _ _ Step (itemB _ _ _ Ew)) as Run.
 exists q2. do 2 eexists. exists e2. split;[exact Run|]. split;[unfold p in *;lia|]. split;[exact Mf|].
 rewrite Eq,lin3f15_child.older_item. reflexivity.
Qed.
Goal True. pose proof fall_four_again as X. pose proof lin3ya9_fread.fall_four as Y. let a:=type of X in let b:=type of Y in constr_eq a b. exact I. Qed.
End lin3yb2_read.
