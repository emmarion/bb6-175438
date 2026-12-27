(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c1_to_z09_fold c3_to_d28_climb c6_to_m1_ucert e105_to_e107_skel e105_to_e608_balance e105_to_e707_train
 e110_to_h08_path e111_to_e612_bound e126_to_e402_gate e131_to_e197_turn e131_to_f44_vnil e202_to_i05_turn e206_to_e742_upper e20_to_ex5_tie
 e259_to_i38_budget e409_to_h50_bridge e426_to_f44_endv e445_to_i49_final e472_to_e741_even e491_to_e706_join e51_to_e111_item e56_to_e57_ev
 e674_to_i47_put e687_to_x04_spent e714_to_x04_gap e72_to_e76_stop e741_to_v11_wordall e742_to_v05_band e74_to_e196_spill e84_to_e714_step
 e93_to_e612_life f02_to_zq_fold f17_to_h93_rows.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3i10_room.
Import lin3k_phi lin3b2_rle lin3e107_cfold lin3e714_reserve lin3e111_marg lin3e105_skel lin3e741_wake lin3e471_wake lin3e471_margin lin3e740_train
 lin3e740_end lin3e714_train lin3f10_guard lin3e626_kind lin3e133_vlife lin3e133_foldv lin3f44_vnil lin3e93_sweep lin3f44_endv lin3h84_ice.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e653_start.horizonX lin3e107_sweep.vfrzX vmk vend p4 BQ.
Lemma lin_p4 J : 3<=J -> (4*Z.of_nat J+5<=p4 J)%Z.
Proof.
 intro H. rewrite p4_eq. replace J with (3+(J-3)) by lia. generalize (J-3). intro k.
 induction k as [|k IH].
 - cbn. lia.
 - replace (Z.of_nat (3+S k)) with (Z.succ (Z.of_nat (3+k))) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.
Theorem end_ice_cap r P y b p s R :
 rOK r -> 128<=p -> p+2<=P -> 66<=y -> y+p+5<=limit p ->
 suffix FrozenV p=den R 0inf -> margin r (p4 P) KE 1 y b s ->
 exists obj len h I b',StepOKC s obj len (KE,[h],y+p+3,I) /\ obj 0inf=den R 0inf /\
  h<=1 /\ margin r (p4 P) KE 1 (y+p+3) b' (KE,[h],y+p+3,I) /\
  finishPay P<=len /\ len<=8*Lp (S p)+4*S p+14+finishPay P.
Proof.
 intros R0 L LP Q U Tail H. pose proof R0 as [R1 _].
 assert (Room:trainRoom P y p) by (unfold trainRoom;lia).
 pose proof (wake_space _ _ _ Room) as [L0 U0].
 assert (Y:y+p+5<=limit P).
 { unfold limit in *. pose proof (Nat.pow_le_mono_l (4*p+16) (4*P+16) 2 ltac:(lia)). lia. }
 pose proof (big_price P ltac:(lia)) as Big.
 destruct (bounds_r r (p4 P) KE 1 y b s R0 Big ltac:(lia) H) as (m & M & B & C).
 destruct (fzV_fzW (S p) ltac:(lia)) as (YY & EY & FW).
 assert (Obj:forall g,fzW (S p) YY ([S0]^^g *> 0inf)=den R 0inf).
 { intro g. rewrite lin3e44_reach.zeros_blank,<-FW,<-Tail. reflexivity. }
 destruct s as [[[k hd] j] I]. destruct H as [(-> & Len & -> & _) _].
 unfold keep in C. cbn [isV] in C.
 destruct hd as [|h [|i l]];cbn [length] in Len;[lia| |lia].
 destruct (head_margin _ _ _ (S p) _ M B L0) as (H1 & Low & High & Cost & Next & Ratio).
 assert (F:margin r (p4 P) KE 0 (S y) 4 (woke y (S p) I)).
 { split.
   - unfold woke,fits. rewrite head_res. unfold new_res,bokP.
     destruct (Nat.even (bres I));repeat split;try reflexivity;right;left;auto.
   - exists (frzM KE m (frzroom KE (S p))). split;[exact Next|].
     unfold keep,frzM in *. cbn [isV] in *.
     lin3xs6_rel.resc. }
 destruct (vtrain_ice r P (S y) p _ R0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) F)
   as (d & h' & I' & b' & E & -> & Hh & Good).
 replace (S y+p+2) with (y+p+3) in * by lia.
 exists (fun rr => fzW (S p) YY ([S0]^^(NV (S p)+finishPay P) *> rr)),(length (fzWL (S p) YY (NV (S p)+finishPay P))).
 exists h',I',b'. split;[|split;[apply Obj|split;[exact Hh|split;[exact Good|
   rewrite (lin3e133_foldv.fzWL_len (S p) YY ltac:(lia) EY);lia]]]].
 apply (wakeV_join _ _ _ _ (woke y (S p) I));[|exact E].
 intros W G Rp.
 exact (counted_vhead (S p) YY ltac:(lia) EY y I h (finishPay P) H1 Low High Cost W G Rp).
Qed.
End lin3i10_room.

Module lin3v11_ice.
Import lin3e608_fold lin3e221_loop lin3r_rules lin3b2_rle lin3d25_comp lin3d25_train lin3d27_death lin3e35_kap lin3e96_ind lin3e91_chain
 lin3e107_cfold lin3e714_reserve lin3e123_tg lin3e111_marg lin3f27_link lin3e740_train lin3e740_end lin3e707_cost lin3e714_train lin3f10_guard
 lin3e626_kind lin3e93_sweep lin3h84_ice lin3i10_room.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter lin3e653_start.horizonX
 lin3e107_sweep.vfrzX vmk vend p4 BQ.
Lemma boundsG_cap r X k h q b s :
 lin3xs6_rel.rOK r -> (64<=X)%Z -> (BQ q<=X)%Z -> lin3xs6_rel.margin r X k h q b s ->
 exists m,Mg s m /\ (BQ q<=m)%Z /\ (zl s<=32768*(32768*(m-keep k X)))%Z.
Proof.
 intros [R1 R2] A Q (F & m & M & B). exists m. split;[exact M|].
 rewrite (zl_fits _ _ F) in B.
 pose proof (zlK_ge (k,h,q,b)) as D. cbn [lin3e123_tg.qK] in D. assert (0<p4 q)%Z by (rewrite p4_eq;apply Z.pow_pos_nonneg;lia).
 assert (N0:(0<=m-keep k X)%Z) by nia.
 assert (N1:(r*(m-keep k X)<=1073741824*(m-keep k X))%Z) by (apply Z.mul_le_mono_nonneg_r;assumption).
 split;[unfold keep in *;destruct (isV k);lia|].
 rewrite (zl_fits _ _ F). lia.
Qed.
Lemma boundsG r X k h q b s :
 rOK r -> (64<=X)%Z -> (BQ q<=X)%Z -> margin r X k h q b s ->
 exists m,Mg s m /\ (BQ q<=m)%Z /\ (zl s<=32768*(32768*(m-keep k X)))%Z.
Proof. intros (R & _) A Q F. exact (boundsG_cap 1073741824 X k h q b s ltac:(unfold lin3xs6_rel.rOK;lia) A Q (lin3xs6_rel.marginF_cap r X k h q b s R F)). Qed.
Theorem ice_sweep_capG r m P q p b R c j e :
 rOK r ->
 trainRoom P q p -> 66<=q -> suffix FrozenV p=den R 0inf ->
 lin3i44_wake.measuredRearR r e m P q b R c ->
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
 pose proof (lin3f40_pay.margin_endOK r (p4 P) KE 1 (q+p+3) b' _ R0 PP ltac:(clear - L Q;lia) M) as [Hq HF].
 destruct (lin3e136_fs.death_E_blank s obj len (q+p+3) I Hq h Run HF W G Rp (Lpin m) t) as (X & Path & EX).
 assert (P1:(0<=p4 (S (q+p+3)))%Z) by (rewrite p4_eq;apply Z.pow_nonneg;(clear; lia)).
 assert (P2:(Z.of_nat h*p4 (S (q+p+3))<=p4 (S (q+p+3)))%Z) by (clear - Hh P1; nia).
 assert (FP:Z.of_nat (finishPay P)=p4 P) by (unfold finishPay;lia).
 pose proof (lin3e742_level.credit_limit m j J1 J2 J3) as C0.
 assert (C2:(4^(j+10)<=p4 P)%Z) by (rewrite p4_eq;apply Z.pow_le_mono_r;lia).
 assert (Cr:(lin3e91_chain.thrD m<=p4 P)%Z).
 { unfold lin3e206_toll.credit in C0. cbv zeta in C0.
   match type of C0 with context[p4 ?x] => assert (C1:(0<=p4 x)%Z) by (rewrite p4_eq;apply Z.pow_nonneg;(clear;lia)) end.
   clear - C0 C1 C2. lia. }
 assert (HX:2<=X) by lia.
 assert (Reg:(lin3e91_chain.thrD m<=Z.of_nat (X-2))%Z) by (clear - C2 Cr EX FP HF L Len P2 Q; lia).
 assert (Big:(lin3e206_toll.credit m+3*p4 (q+p+3-17)<=Z.of_nat (X-2))%Z).
 { assert (UL:q+p+3<=limit P).
   { pose proof (lin3f27_link.limit_mono p P ltac:(lia)). (clear - EX H HF J3 L P2 Q U; lia). }
   destruct (boundsG r (p4 P) KE 1 (q+p+3) b' _ Rr (big_price P ltac:((clear - D EX HF J3 L P2 Q; lia))) (small_cost P (q+p+3) ltac:(lia) UL) M)
     as (tt & Mt & Bt & Ct).
   destruct Mt as [_ Mt]. cbn [zl] in Ct. change (keep KE (p4 P)) with (32*p4 P)%Z in Ct.
   pose proof (lin_p4 (q+p+3-17) ltac:(lia)) as L1.
   assert (L7:(p4 (q+p+3)=17179869184*p4 (q+p+3-17))%Z).
   { rewrite !p4_eq. change 17179869184%Z with (4^17)%Z. rewrite <-Z.pow_add_r by (first [clear - EX HF L P2 Q; lia | clear; lia | lia]). f_equal. lia. }
   assert (L2:(p4 (q+p+3-17)<=p4 (q+p+3-2))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;(first [clear - EX HF L P2 Q; lia | clear; lia | lia])).
   assert (L2b:(p4 (S (q+p+3-17))<=p4 (q+p+3-2))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;(first [clear - EX HF L P2 Q; lia | clear; lia | lia])).
   assert (L2c:(p4 (S (q+p+3-17))=4*p4 (q+p+3-17))%Z) by (rewrite !p4_eq,Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity).
   assert (L3:(p4 (q+p+3)=16*p4 (q+p+3-2))%Z).
   { rewrite !p4_eq. change 16%Z with (4^2)%Z. rewrite <-Z.pow_add_r by (first [clear - EX HF L P2 Q; lia | clear; lia | lia]). f_equal. clear - EX HF J3 L P2 Q;lia. }
   assert (L4:(p4 (S (q+p+3))=4*p4 (q+p+3))%Z) by (rewrite !p4_eq,Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity).
   pose proof (big_price P ltac:(clear - D EX HF J3 L P2 Q;lia)) as L5.
   assert (L6:(Z.of_nat h=0 \/ Z.of_nat h=1)%Z) by lia.
   set (cr:=lin3e206_toll.credit m) in *. set (pj:=p4 (q+p+3)) in *. set (pk:=p4 (q+p+3-17)) in *.
   set (ps:=p4 (S (q+p+3))) in *. set (pp:=p4 P) in *. set (p2:=p4 (q+p+3-2)) in *. set (e4:=(4^(j+10))%Z) in *.
   clearbody cr pj pk ps pp p2 e4.
   rewrite L2c in L2b. clear L2c.
   clear - EX HX L1 L2 L2b L3 L4 L5 L6 L7 C0 C2 FP Len Mt Ct. destruct L6 as [L6|L6];rewrite L6 in Mt;(clear - C0 C2 Ct EX FP L1 L4 L5 L7 Len Mt;lia). }
 assert (Cap:forall gd:nat,
   (Z.of_nat gd=lin3e91_chain.gfar (S m) (lin3e96_ind.Fb0of m (N.of_nat (X-2)))-4
     -lin3d25_comp.Uout (P0K (S (S m)+2))-lin3d27_death.Kd (P0K (S (S m)+2)))%Z -> (Z.of_nat gd<=p4 (e-3))%Z).
 { intros gd Eg.
   pose proof (lin3e197_guard.regular_gap m (N.of_nat (X-2)) ltac:(rewrite nat_N_Z;exact Reg)) as V. cbv zeta in V.
   rewrite V,nat_N_Z in Eg.
   pose proof (lin3e618_low.small_offset m (q+p+3) E3) as So.
   assert (UL:q+p+3<=limit P).
   { pose proof (lin3f27_link.limit_mono p P ltac:(lia)). clear - EX H HF J3 L P2 Q U;lia. }
   destruct (boundsG r (p4 P) KE 1 (q+p+3) b' _ Rr (big_price P ltac:(lia)) (small_cost P (q+p+3) ltac:(lia) UL) M)
     as (tt & Mt & Bt & Ct).
   destruct Mt as [_ Mt]. cbn [zl] in Ct. change (keep KE (p4 P)) with (32*p4 P)%Z in Ct.
   assert (L4:(p4 (S (q+p+3))=4*p4 (q+p+3))%Z) by (rewrite !p4_eq,Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity).
   assert (IB:(I<=p4 (S (q+p+3)))%Z).
   { assert (0<p4 (q+p+3))%Z by (rewrite p4_eq;apply Z.pow_pos_nonneg;(clear - Hq;lia)).
     assert (0<=Z.of_nat h*(4*p4 (q+p+3)))%Z by (apply Z.mul_nonneg_nonneg;(clear - Ct EX FP HF L L4 Mt P2 Q;lia)). lia. }
   assert (LB:(Z.of_nat len<=17*p4 P)%Z).
   { pose proof (lin3e136_gap.p4_Lp (S p)) as PL.
     assert (C1:(p4 (S (S p))<=p4 P)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia).
     pose proof (lin_p4 P ltac:(clear - D EX HF L P2 Q;lia)) as C3. clear - PL C1 C3 LenU FP D. lia. }
   pose proof (lin3e757_bound.paid_length P e _ len E1 Sp LB) as T1.
   pose proof (lin3e618_room.total_room (q+p+3) e _ E2 T1) as T2.
   unfold lin3e757_bound.span in T1,T2.
   set (mg:=lin3e197_guard.minGap m) in *. set (th:=lin3e91_chain.thrD m) in *.
   set (ps:=p4 (S (q+p+3))) in *. set (pe:=p4 (e-3)) in *. set (cl:=clS s W) in *.
   clearbody mg th ps pe cl. clear - Eg So IB T2 EX HX. lia. }
 replace (q+p+3) with (S (q+p+2)) in * by (clear;lia).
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
End lin3v11_ice.
