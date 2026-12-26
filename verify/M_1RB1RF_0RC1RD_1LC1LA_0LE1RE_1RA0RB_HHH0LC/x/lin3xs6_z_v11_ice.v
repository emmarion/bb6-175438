(* lin3xs6_z_v11_ice: lin3v11_ice WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v11_ice. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3d25_comp lin3d25_train lin3d27_death lin3e107_cfold lin3e111_marg lin3e123_tg lin3e136_fs lin3e136_gap lin3e197_guard lin3e206_toll lin3e221_loop lin3e35_kap lin3e51_wake lin3e56_memo lin3e608_fold lin3e618_low lin3e618_room lin3e626_kind lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e72_ind lin3e740_end lin3xs6_z_e740_end lin3e740_train lin3xs6_z_e740_train lin3e742_level lin3e757_bound lin3e91_chain lin3e91_sweep lin3e93_sweep lin3e96_ind lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3f40_pay lin3xs6_z_f40_pay lin3h84_ice lin3xs6_z_h84_ice lin3i10_room lin3xs6_z_i10_room lin3i44_wake lin3xs6_z_i44_wake lin3r_rules.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e35_kap lin3e91_chain lin3e107_cfold lin3e111_marg lin3e123_tg lin3e608_fold lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e107_cfold lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e107_cfold lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3e107_cfold lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3d25_comp lin3d25_train lin3d27_death.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e96_ind lin3e91_chain lin3e93_sweep.
From L3 Require Import lin3e107_cfold lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e707_cost lin3e123_tg lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e111_marg lin3e626_kind lin3e740_train lin3xs6_z_e740_train lin3f27_link lin3xs6_z_f27_link lin3e93_sweep.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e707_cost lin3e714_train lin3xs6_z_e714_train lin3e740_train lin3xs6_z_e740_train.
From L3 Require Import lin3e740_train lin3xs6_z_e740_train lin3e740_end lin3xs6_z_e740_end lin3e707_cost lin3e714_train lin3xs6_z_e714_train lin3f10_guard lin3xs6_z_f10_guard lin3e626_kind lin3e93_sweep.
From L3 Require Import lin3h84_ice lin3xs6_z_h84_ice lin3i10_room lin3xs6_z_i10_room.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3v11_ice.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Lemma boundsG r X k h q b s :
 rOK r -> (64<=X)%Z -> (BQ q<=X)%Z -> margin r X k h q b s ->
 exists m,Mg s m /\ (BQ q<=m)%Z /\ (zl s<=32768*(32768*(m-keep k X)))%Z.
Proof. intros (R & _) A Q F. exact (lin3v11_ice.boundsG 1073741824 X k h q b s ltac:(unfold lin3f10_guard.rOK;lia) A Q (lin3xs6_rel.marginF_cap r X k h q b s R F)). Qed.
Theorem ice_sweep_capG r m P q p b R c j e :
 rOK r ->
 trainRoom P q p -> 66<=q -> suffix FrozenV p=den R 0inf ->
 lin3xs6_z_i44_wake.measuredRearR r e m P q b R c ->
 (4*Z.of_nat (lin3e56_memo.lp (lin3e72_ind.seqL m))+12<=j)%Z -> (2*Z.of_nat (lin3e56_memo.lp (lin3e72_ind.seqL (S m)))<=j)%Z ->
 (2*Z.of_nat (P0K (S (S m)+2))+2<=j)%Z -> (j+10<=Z.of_nat P)%Z ->
 P+8<=e -> q+p+3+5<=e -> S (P0K (level m))<=q+p+3 ->
 exists a gd,
  (lin3e206_toll.credit m+3*p4 (q+p+3-17)<=Z.of_nat a)%Z /\
  (lin3e91_chain.thrD m<=Z.of_nat a)%Z /\ (Z.of_nat gd<=p4 (e-3))%Z /\
  (Z.of_nat gd=lin3e91_chain.gfar (S m) (lin3e96_ind.Fb0of m (N.of_nat a))-4
     -lin3d25_comp.Uout (P0K (S (S m)+2))-lin3d27_death.Kd (P0K (S (S m)+2)))%Z /\
  c -[tm]->+ lin3e96_ind.DthAt (S m) (lin3e91_chain.Fb1R (S m)) false gd (iceFar (q+p+3)).
Proof.
 intros Rr (L & D & Q0 & U) Q Tail (s & W & G & t & F & Rp & -> & Sp) J1 J2 J3 J4 E1 E2 E3.
 pose proof Rr as R0.
 destruct (end_ice_cap r P q b p s R R0 L D Q U Tail F) as (obj & len & h & I & b' & Run & E & Hh & M & Len & LenU).
 assert (PP:(0<=p4 P)%Z) by (rewrite p4_eq;apply Z.pow_nonneg;lia).
 pose proof (lin3xs6_z_f40_pay.margin_endOK r (p4 P) KE 1 (q+p+3) b' _ R0 PP ltac:(lia) M) as [Hq HF].
 destruct (lin3e136_fs.death_E_blank s obj len (q+p+3) I Hq h Run HF W G Rp (Lpin m) t) as (X & Path & EX).
 assert (P1:(0<=p4 (S (q+p+3)))%Z) by (rewrite p4_eq;apply Z.pow_nonneg;lia).
 assert (P2:(Z.of_nat h*p4 (S (q+p+3))<=p4 (S (q+p+3)))%Z) by nia.
 assert (FP:Z.of_nat (finishPay P)=p4 P) by (unfold finishPay;lia).
 pose proof (lin3e742_level.credit_limit m j J1 J2 J3) as C0.
 assert (C2:(4^(j+10)<=p4 P)%Z) by (rewrite p4_eq;apply Z.pow_le_mono_r;lia).
 assert (Cr:(lin3e91_chain.thrD m<=p4 P)%Z).
 { unfold lin3e206_toll.credit in C0. cbv zeta in C0.
   match type of C0 with context[p4 ?x] => assert (C1:(0<=p4 x)%Z) by (rewrite p4_eq;apply Z.pow_nonneg;lia) end.
   clear - C0 C1 C2. lia. }
 assert (HX:2<=X) by lia.
 assert (Reg:(lin3e91_chain.thrD m<=Z.of_nat (X-2))%Z) by lia.
 assert (Big:(lin3e206_toll.credit m+3*p4 (q+p+3-17)<=Z.of_nat (X-2))%Z).
 { assert (UL:q+p+3<=limit P).
   { pose proof (lin3f27_link.limit_mono p P ltac:(lia)). lia. }
   destruct (boundsG r (p4 P) KE 1 (q+p+3) b' _ Rr (big_price P ltac:(lia)) (small_cost P (q+p+3) ltac:(lia) UL) M)
     as (tt & Mt & Bt & Ct).
   destruct Mt as [_ Mt]. cbn [zl] in Ct. change (keep KE (p4 P)) with (32*p4 P)%Z in Ct.
   pose proof (lin_p4 (q+p+3-17) ltac:(lia)) as L1.
   assert (L7:(p4 (q+p+3)=17179869184*p4 (q+p+3-17))%Z).
   { rewrite !p4_eq. change 17179869184%Z with (4^17)%Z. rewrite <-Z.pow_add_r by lia. f_equal. lia. }
   assert (L2:(p4 (q+p+3-17)<=p4 (q+p+3-2))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia).
   assert (L2b:(p4 (S (q+p+3-17))<=p4 (q+p+3-2))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia).
   assert (L2c:(p4 (S (q+p+3-17))=4*p4 (q+p+3-17))%Z) by (rewrite !p4_eq,Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity).
   assert (L3:(p4 (q+p+3)=16*p4 (q+p+3-2))%Z).
   { rewrite !p4_eq. change 16%Z with (4^2)%Z. rewrite <-Z.pow_add_r by lia. f_equal. lia. }
   assert (L4:(p4 (S (q+p+3))=4*p4 (q+p+3))%Z) by (rewrite !p4_eq,Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity).
   pose proof (big_price P ltac:(lia)) as L5.
   assert (L6:(Z.of_nat h=0 \/ Z.of_nat h=1)%Z) by lia.
   set (cr:=lin3e206_toll.credit m) in *. set (pj:=p4 (q+p+3)) in *. set (pk:=p4 (q+p+3-17)) in *.
   set (ps:=p4 (S (q+p+3))) in *. set (pp:=p4 P) in *. set (p2:=p4 (q+p+3-2)) in *. set (e4:=(4^(j+10))%Z) in *.
   clearbody cr pj pk ps pp p2 e4.
   rewrite L2c in L2b. clear L2c.
   clear - EX HX L1 L2 L2b L3 L4 L5 L6 L7 C0 C2 FP Len Mt Ct. destruct L6 as [L6|L6];rewrite L6 in Mt;lia. }
 assert (Cap:forall gd:nat,
   (Z.of_nat gd=lin3e91_chain.gfar (S m) (lin3e96_ind.Fb0of m (N.of_nat (X-2)))-4
     -lin3d25_comp.Uout (P0K (S (S m)+2))-lin3d27_death.Kd (P0K (S (S m)+2)))%Z -> (Z.of_nat gd<=p4 (e-3))%Z).
 { intros gd Eg.
   pose proof (lin3e197_guard.regular_gap m (N.of_nat (X-2)) ltac:(rewrite nat_N_Z;exact Reg)) as V. cbv zeta in V.
   rewrite V,nat_N_Z in Eg.
   pose proof (lin3e618_low.small_offset m (q+p+3) E3) as So.
   assert (UL:q+p+3<=limit P).
   { pose proof (lin3f27_link.limit_mono p P ltac:(lia)). lia. }
   destruct (boundsG r (p4 P) KE 1 (q+p+3) b' _ Rr (big_price P ltac:(lia)) (small_cost P (q+p+3) ltac:(lia) UL) M)
     as (tt & Mt & Bt & Ct).
   destruct Mt as [_ Mt]. cbn [zl] in Ct. change (keep KE (p4 P)) with (32*p4 P)%Z in Ct.
   assert (L4:(p4 (S (q+p+3))=4*p4 (q+p+3))%Z) by (rewrite !p4_eq,Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity).
   assert (IB:(I<=p4 (S (q+p+3)))%Z).
   { assert (0<p4 (q+p+3))%Z by (rewrite p4_eq;apply Z.pow_pos_nonneg;lia).
     assert (0<=Z.of_nat h*(4*p4 (q+p+3)))%Z by (apply Z.mul_nonneg_nonneg;lia). lia. }
   assert (LB:(Z.of_nat len<=17*p4 P)%Z).
   { pose proof (lin3e136_gap.p4_Lp (S p)) as PL.
     assert (C1:(p4 (S (S p))<=p4 P)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia).
     pose proof (lin_p4 P ltac:(lia)) as C3. clear - PL C1 C3 LenU FP D. lia. }
   pose proof (lin3e757_bound.paid_length P e _ len E1 Sp LB) as T1.
   pose proof (lin3e618_room.total_room (q+p+3) e _ E2 T1) as T2.
   unfold lin3e757_bound.span in T1,T2.
   set (mg:=lin3e197_guard.minGap m) in *. set (th:=lin3e91_chain.thrD m) in *.
   set (ps:=p4 (S (q+p+3))) in *. set (pe:=p4 (e-3)) in *. set (cl:=clS s W) in *.
   clearbody mg th ps pe cl. clear - Eg So IB T2 EX HX. lia. }
 replace (q+p+3) with (S (q+p+2)) in * by lia.
 destruct (ice_death m (N.of_nat (X-2)) (q+p+2) ltac:(rewrite nat_N_Z;exact Reg)) as (gd & Eg & Dd).
 rewrite Nat2N.id in Dd.
 exists (X-2),gd. split;[exact Big|]. split;[exact Reg|]. split;[exact (Cap gd Eg)|]. split;[exact Eg|].
 refine (progress_trans _ _ _ _ _ Dd).
 unfold counted. rewrite <-E.
 replace (S (q+p+2)-1) with (q+p+2) in Path by lia.
 eapply evstep_progress_trans;[exact Path|].
 unfold iceFar. cbn [lin3e51_wake.dts trainR].
 exact (ice_walk X _ _ _ HX (lin3e91_sweep.pinchK_ge2 m)).
Qed.
