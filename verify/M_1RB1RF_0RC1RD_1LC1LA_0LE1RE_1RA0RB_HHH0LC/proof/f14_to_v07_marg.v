(* 10 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper.
From L3 Require Import b2_to_e25_far2 e101_to_e121_lev e105_to_e107_skel e105_to_e707_train e111_to_e612_bound e115_to_e362_gate e123_to_e707_start
 e126_to_e402_gate e12_to_e17_bval e131_to_f44_vnil e138_to_e758_atom e17_to_f74_low e184_to_e227_upper e200_to_i39_walk e202_to_i05_turn
 e20_to_ex5_tie e213_to_e220_choice e213_to_e221_partial e259_to_i38_budget e308_factor_to_test e331_pack_to_pack e33_to_e115_p10 e448_to_f23_slots
 e450_to_xi2_site e477_to_f03_head e491_to_e706_join e51_to_e111_item e683_to_e758_ice e708_to_e709_stage e708_to_x04_series e714_to_x04_gap
 e741_to_v11_wordall e74_to_e196_spill e82_to_e456_cap e83_to_e89_tokj e84_to_e714_step e84_to_zq_form e89_to_e701_range e92_to_e509_factor
 e93_to_e612_life f11_to_f80_f12_child f14_to_v04_gain f14_to_v16_word f15_to_w59_price h94_to_x28_fser v07_to_xs8_lad.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3f14_dead.
Import Individual62 lin3e105_skel lin3e111_marg lin3e35_kap lin3e108_l1s lin3e709_body lin3e709_stage lin3e707_train lin3e707_token lin3f10_guard
 lin3f12_gap lin3e93_sweep lin3e714_reserve lin3f13_dead.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem dead_lift r k b q c g Y s :
 rOK r -> rOK (r+1) -> 3<=k -> 64<=q -> q+PK k+1<=lin3e707_train.ceiling k -> (c=2 \/ c=4) ->
 (64<=Y)%Z -> (lin3xs6_rel.liftR r (Y) (q+PK k)) ->
 (BQ (q+PK k)<=Z.of_N g<=64*Y)%Z -> afterM r k b q c s ->
 exists d,vobj s (view k (OFull (g,[])))=Some d /\
 (if b then margin (r+1) Y KE 0 (q+PK k+3) (rN g) d else margin (r+1) Y KV 0 (q+PK k+3) (rN g) d).
Proof.
 intros R0 R1 K Q C Cc Y0 Lf (Lo & Hi) F.
 destruct (large_scale k K) as (P & A & B).
 assert (P1:1<=PK k<=PK k) by (unfold PK;lia).
 assert (X0:(0<=p4 (PK k))%Z) by lia.
 unfold view. cbn [vobj core lastG].
 destruct b;unfold afterM in F.
 - destruct (units_any r k K1 1 q c s (PK k) R0 K ltac:(discriminate) P1 Q Cc F) as (a & E & G1).
   rewrite E. replace (q+PK k+3) with (3+(q+PK k)) by lia.
   pose proof (lift_reserve r _ Y _ _ _ _ _ ltac:(unfold rOK in R0;lia) X0 ltac:(lia) Lf G1) as G2.
   apply (end_r (r+1)%Z) with (k:=K1) (h:=1) (q:=q+PK k);try assumption;try discriminate;try lia;reflexivity.
 - destruct (units_any r k KE 0 q c s (PK k) R0 K ltac:(discriminate) P1 Q Cc F) as (a & E & G1).
   rewrite E. replace (q+PK k+3) with (3+(q+PK k)) by lia.
   pose proof (lift_reserve r _ Y _ _ _ _ _ ltac:(unfold rOK in R0;lia) X0 ltac:(lia) Lf G1) as G2.
   apply (end_r (r+1)%Z) with (k:=KE) (h:=0) (q:=q+PK k);try assumption;try discriminate;try lia;reflexivity.
Qed.
End lin3f14_dead.

Module lin3f80_f14_child.
Import lin3e221_loop lin3b2_rle lin3e20_zone lin3e712_rest lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e213_pair lin3e222_pair lin3e223_token
 lin3e223_cycle lin3e223_place lin3e224_rear lin3e368_origin lin3e35_kap lin3e700_space lin3e787_stop lin3f01_enter lin3e699_guard lin3e705_end
 lin3e706_single lin3e706_join lin3e709_walk lin3f01_site lin3f01_guard lin3e707_token lin3e707_train lin3e112_join lin3f10_guard lin3f11_walk
 lin3f11_child lin3e707_cost lin3e123_tg lin3f13_dead lin3f14_gap lin3f14_dead lin3e93_sweep lin3f14_child.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Theorem child_dead n q rear h a t g R Fb :
 let m:=S n in let k:=level n in let u:=turnsLeft m h in
 let b:=lastSide false u in
 let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 7<=k -> k mod 4=0 -> partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lastTurn k=q -> chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 tailData n q rear CrossFour h a t g R -> (L6K k<=g)%N ->
 exists s mm, carryData k (20+8*q+8) (S (S (3+2*q))) s mm /\
 let cr:=cycleRear k j d (lowerGap k j d (bigToken s mm)) in
 let O:=trailRuns (previousGaps k q) rear in
 exists e w obj len,
  lin3f79_base.StepOKL (scE m Fb) obj len e /\ deadM 18 k b w e /\
  w+(if b then 2 else 0)=2*PK k+5+u*(PK k+3)+t+offM false u /\
  3*PK k+8<=w /\
  incoming m (tailSeed m+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den (olderRuns k cr O) 0inf).
Proof.
 intros m k u b j d K7 K4 Room Room2 Last Stop Ar TD Pay.
 destruct (lin3f80_f12_child.child_gap n q rear h a t g R Fb K7 K4 Room Room2 Stop Ar TD Pay)
   as (d0 & w & c & obj & len & Run & Af & Cc & Sz & Wl & I).
 fold m k u b in Run,Af,Cc,Sz,Wl,I.
 destruct (four_series n q rear h a t g R Room Room2 Stop Ar TD Pay) as (_ & T1 & Sm).
 fold m k u in Sm.
 pose proof (count_small n) as Cs. fold m k in Cs.
 assert (K:3<=k) by lia.
 destruct TD as (_ & s & mm & CD & TDm). cbv zeta in TDm. fold k in CD,TDm.
 destruct TDm as (_ & _ & _ & ER).
 exists s,mm. split;[exact CD|]. cbv zeta.
 pose proof (stop_exact k q (PeanoNat.Nat.lt_le_incl _ _ K7) Last) as St. rewrite Stop in St.
 destruct St as (_ & Pay2 & Three & _).
 replace (20+8*(q+2)) with j in Pay2,Three by (unfold j,firstIndex,origin;lia).
 fold d in Pay2,Three.
 destruct (cycle_band k j d K Pay2 Three) as ((G1 & G2) & G3).
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (OM:offM false u<=2) by (unfold offM;destruct (Nat.even u);(clear;lia)).
 assert (U1:u<=P0K k) by lia. assert (U2:t<=P0K k) by (clear - Big Cs Sm k m u;lia).
 assert (C:w+PK k+1<=lin3e707_train.ceiling k).
 { unfold PK,lin3e707_train.ceiling in *. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) U1). destruct b;(first [clear - Big Cs G3 H OM Sm Sz T1 U2 Wl d j k m u; nia | clear - Big Cs G3 H OM Sm Sz U2 Wl d j k m u; nia | nia]). }
 pose proof (small_cost (P0K k) (w+PK k) ltac:(lia) ltac:(unfold lin3e707_train.ceiling in C;lia)) as V.
 assert (S4:(p4 (sizeM k)=256*(p4 (PK k)*p4 (PK k)))%Z).
 { unfold sizeM,PEof. replace (2*PK k+4) with (4+(PK k+PK k)) by (clear - k;lia).
   rewrite !p4_addZ. reflexivity. }
 set (gg:=N.of_nat (produced k j d)) in *.
 assert (Gz:Z.of_N gg=Z.of_nat (produced k j d)) by (unfold gg;apply nat_N_Z).
 destruct (dead_lift 17 k b w c gg (p4 (sizeM k)) d0 ltac:(unfold rOK;(clear; lia)) ltac:(unfold rOK;(clear; lia))
   K ltac:(unfold PK in Wl;(clear - Big Wl k; lia)) C ltac:(tauto) ltac:(rewrite S4;(clear - Big Cs G1 G2 G3 Last OM Room2 U1 d j k m u; nia))
   (lift_ok 17 (sizeM k) (w+PK k) ltac:(unfold rOK;(clear; lia)) ltac:(unfold sizeM,PEof;unfold PK in *;(clear - Big Wl k; lia)))
   ltac:(rewrite Gz,S4;split;(first [clear - B1 B2 Big G1 G2 G3 OM V d gg j k u; nia | clear - B1 B2 G1 G2 G3 OM V d gg j k u; nia | clear - Big G2 G3 d j k; nia | nia])) Af) as (e & E & Me).
 assert (Rg:lin3e105_skel.rN gg=3).
 { unfold lin3e105_skel.rN.
   assert (X:Z.of_N (gg mod 4)=3%Z) by (rewrite N2Z.inj_mod,Gz;exact G3). clear - X gg;lia. }
 rewrite Rg in Me.
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.word_lawL _ _ _ _ E)) as Run2.
 exists e,(w+PK k+3). do 2 eexists. split;[exact Run2|].
 split;[unfold deadM;destruct b;exact Me|].
 split;[destruct b;(clear - Sz k u;lia)|]. split;[(clear - Wl k;lia)|].
 rewrite I,ER,dead_render. reflexivity.
Qed.
End lin3f80_f14_child.

Module lin3f80_f15_child.
Import lin3e221_loop lin3b2_rle lin3e20_zone lin3e712_rest lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e213_pair lin3e223_token lin3e223_cycle
 lin3e223_place lin3e224_rear lin3e368_origin lin3e35_kap lin3e700_space lin3e787_stop lin3e699_guard lin3e705_end lin3e706_single lin3e706_join
 lin3e709_walk lin3f01_site lin3f01_guard lin3e707_token lin3e707_train lin3e112_join lin3f10_guard lin3f11_walk lin3f11_child lin3e714_reserve
 lin3e714_train lin3e707_cost lin3e213_train lin3e216_room lin3e51_wakef lin3e17_law lin3f14_child lin3f15_lift lin3e93_sweep lin3f15_child.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Theorem child_frozen n q rear h a t g R Fb :
 let m:=S n in let k:=level n in let u:=turnsLeft m h in
 let b:=lastSide false u in
 let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 7<=k -> k mod 4=0 -> partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lastTurn k=q -> chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 tailData n q rear CrossFour h a t g R -> (L6K k<=g)%N ->
 exists s mm, carryData k (20+8*q+8) (S (S (3+2*q))) s mm /\
 let cr:=cycleRear k j d (lowerGap k j d (bigToken s mm)) in
 let O:=trailRuns (previousGaps k q) rear in
 rearPrice k cr ->
 exists e w obj len,
  lin3f79_base.StepOKL (scE m Fb) obj len e /\
  margin 19 (p4 (upperP k)) K1 1 w (lin3e105_skel.rN (N.of_nat cr-bneed (2*PK k+3))) e /\
  w+(if b then 2 else 1)=4*PK k+10+u*(PK k+3)+t+offM false u /\
  incoming m (tailSeed m+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den O 0inf).
Proof.
 intros m k u b j d K7 K4 Room Room2 Last Stop Ar TD Pay.
 destruct (four_series n q rear h a t g R Room Room2 Stop Ar TD Pay) as (_ & T1 & Sm).
 fold m k u in Sm.
 pose proof (count_small n) as Cs. fold m k in Cs.
 destruct (lin3f80_f14_child.child_dead n q rear h a t g R Fb K7 K4 Room Room2 Last Stop Ar TD Pay)
   as (s & mm & CD & e0 & w0 & obj & len & Run & Dm & Sz & Wl & I).
 fold m k u b j d in Run,Dm,Sz,Wl,I.
 exists s,mm. split;[exact CD|]. cbv zeta. intros (Bc & Lo & Hi).
 assert (K:3<=k) by lia.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (OM:offM false u<=2) by (unfold offM;destruct (Nat.even u);lia).
 assert (U1:u<=P0K k) by (clear - Big Cs Sm T1 k m u; lia). assert (U2:t<=P0K k) by (clear - Big Cs Sm k m u;lia).
 set (p:=2*PK k+3) in *.
 assert (C:w0+p<=lin3e707_train.ceiling k).
 { unfold p,PK,lin3e707_train.ceiling in *. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) U1). destruct b;(clear - Big Cs H OM Room2 Sm Sz T1 U2 d k m p u; nia). }
 assert (C2:w0+p<=limit (sizeM k)).
 { unfold limit,sizeM,PEof,lin3e707_train.ceiling in *. rewrite Nat.pow_2_r in *. unfold PK in *. nia. }
 pose proof (small_cost (P0K k) w0 ltac:(clear - Big k;lia) ltac:(unfold lin3e707_train.ceiling in C;(clear - C k p;lia))) as V0.
 set (q1:=if b then w0 else w0-1).
 pose proof (small_cost (P0K k) (q1+p) ltac:((clear - Big k; lia))
   ltac:(unfold lin3e707_train.ceiling in C;unfold q1;destruct b;lia)) as V1.
 pose proof (LpN_Z p) as Lz. rewrite <-p4_eq,fourS in Lz.
 pose proof (compare_p4 (P0K k) p ltac:(unfold p,PK;(clear - Big k; lia))) as Cp.
 pose proof (compare_p4 (P0K k) (upperP k) ltac:(unfold upperP,Pnx,PK;(clear - Big k; lia))) as Cu.
 assert (Sp:sizeM k=S p) by (unfold sizeM,PEof,p;lia).
 pose proof (fourS p) as F4. rewrite <-Sp in F4.
 assert (Dm2:if b then margin 18 (p4 (sizeM k)) KE 0 w0 3 e0 else margin 18 (p4 (sizeM k)) KV 0 w0 3 e0)
   by (unfold deadM in Dm;destruct b;exact Dm).
 assert (Gp:(lin3e111_marg.BQ (q1+p)<=Z.of_N (N.of_nat (cycleRear k j d (lowerGap k j d (bigToken s mm)))-bneed p)<=64*p4 (upperP k))%Z)
   by (split;(clear - B1 Cu Hi Lo V1 d j k p q1;lia)).
 destruct (frozen_lift 18 (sizeM k) (p4 (upperP k)) (PK k) b w0 e0 (N.of_nat (cycleRear k j d (lowerGap k j d (bigToken s mm))))
   ltac:(unfold rOK;(clear;lia)) ltac:(unfold rOK;(clear;lia)) ltac:(unfold sizeM,PEof,PK;(clear - Big k; lia)) ltac:(clear - Sp k p;lia)
   ltac:(unfold PK in *;(clear - Big Wl k; lia)) C2 ltac:(fold p;(clear - B1 Cp Cu Lo Lz V0 d j k p;lia)) ltac:(fold p;(clear - B1 Cp Cu F4 Lo Lz d j k p;lia)) Bc ltac:(clear - B1 Cu Lo d j k p;lia)
   (lift_ok 18 (upperP k) (q1+p) ltac:(unfold rOK;(clear;lia)) ltac:(unfold q1,upperP,Pnx,p;unfold PK in *;destruct b;(clear - Big Wl k; lia)))
   Gp Dm2) as (e & E & Me).
 fold p q1 in E,Me.
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.vitemVC_okL _ _ _ E)) as Run2.
 exists e,(q1+p+2). do 2 eexists. split;[exact Run2|].
 split;[exact Me|].
 split;[unfold q1,p;destruct b;(first [clear - B1 Cu Lo Sz Wl d j k p u; lia | clear - Sz k u; lia | lia])|].
 rewrite I,older_item. reflexivity.
Qed.
End lin3f80_f15_child.

Module lin3f80_f16_child.
Import lin3e221_loop lin3b2_rle lin3e20_zone lin3e712_rest lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_place lin3e35_kap lin3e700_space
 lin3e787_stop lin3e699_guard lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3f01_site lin3f01_guard lin3e112_join lin3f11_walk
 lin3e714_reserve lin3f16_price lin3e93_sweep.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Theorem child_priced n q rear h a t g R Fb :
 let m:=S n in let k:=level n in let u:=turnsLeft m h in
 let b:=lastSide false u in
 7<=k -> k mod 4=0 -> partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lastTurn k=q -> chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 tailData n q rear CrossFour h a t g R -> (L6K k<=g)%N ->
 let O:=trailRuns (previousGaps k q) rear in
 exists e w obj len,
  lin3f79_base.StepOKL (scE m Fb) obj len e /\
  margin 19 (p4 (upperP k)) K1 1 w 3 e /\
  w+(if b then 2 else 1)=4*PK k+10+u*(PK k+3)+t+offM false u /\
  incoming m (tailSeed m+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den O 0inf).
Proof.
 intros m k u b K7 K4 Room Room2 Last Stop Ar TD Pay O.
 destruct (lin3f80_f15_child.child_frozen n q rear h a t g R Fb K7 K4 Room Room2 Last Stop Ar TD Pay)
   as (s & mm & CD & H).
 fold m k u b in H. cbv zeta in H.
 destruct (rear_price k q s mm (PeanoNat.Nat.lt_le_incl _ _ K7) Last (proj1 Room) Stop CD) as (Pr & Rs).
 cbv zeta in Pr,Rs.
 destruct (H Pr) as (e & w & obj & len & Run & Mg & Sz & I).
 rewrite Rs in Mg. exists e,w,obj,len. exact (conj Run (conj Mg (conj Sz I))).
Qed.
End lin3f80_f16_child.

Module lin3i06_rear.
Import Individual62 lin3e123_tg lin3e714_reserve.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
Lemma margin_mono r r' X j h q b s :
 (1<=r<=r')%Z -> (0<=X)%Z -> margin r X j h q b s -> margin r' X j h q b s.
Proof. intros R _. exact (lin3xs6_rel.marginF_mono r r' X j h q b s R). Qed.
End lin3i06_rear.

Module lin3v04_frozen.
Import Individual62 lin3b1_jump lin3e0_fastphi lin3e17_val lin3e51_wakef lin3e105_skel lin3e107_sweep lin3e111_int lin3e707_train lin3e714_reserve
 lin3e714_train lin3e126_foldz lin3e131_foldw lin3e731_render lin3e131_tgw lin3e136_foldv lin3e111_marg lin3e123_tg lin3e107_skel lin3f10_guard
 lin3f14_frozen lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque vfrzX vmk vend frz1F p4 BQ.
Lemma frozen_k r X h q p s g c :
 rOK r -> (64<=X)%Z -> 64<=q ->
 (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*X)%Z ->
 bchk p g=true -> c=3 \/ c=5 -> margin r X K1 h q c s ->
 exists a,vfrzW s p g=Some a /\ pW s p=p /\ bnW s p=bneed p /\
  margin r X K1 (flipH h) (if Nat.eqb h 1 then S q else q) 0 a.
Proof.
 intros R0 A Q L U G Cc F.
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & Len & -> & R).
 pose proof (bres_lt I) as BL.
 assert (B13:bres I=1 \/ bres I=3) by (unfold bokP in R;lia).
 destruct B13 as [B1|B3].
 - destruct (frz1F_mg Hd q I p m ltac:(lia) M B L B1) as (a & E & H & T).
   exists a. unfold vfrzW,pW,bnW,isW. rewrite B1,G. cbn [Nat.eqb].
   split;[exact E|]. split;[reflexivity|]. split;[reflexivity|]. split.
   + pose proof (frz1F_sk _ _ _ _ _ E B1) as Fi. rewrite Len in Fi. exact Fi.
   + eexists. split;[exact H|]. unfold rOK,keep in *. cbn [isV] in *. lin3xs6_rel.resc.
 - assert (K:kfrzX (K1,h,q,3)=Some (K1,flipH h,(if Nat.eqb h 1 then S q else q),0)) by reflexivity.
   assert (F3:fits (K1,Hd,q,I) (K1,h,q,3)).
   { split;[reflexivity|]. split;[exact Len|]. split;[reflexivity|]. left. lia. }
   destruct (vfrzX_mg K1 Hd q I p g m ltac:(lia) M B L G
     (kfrzX_law _ _ _ _ _ _ K (proj2 (proj2 (proj2 F3))))) as (a & E & H & T).
   exists a. unfold vfrzW,pW,bnW,isW,pZ,bnZ,vfrzZ,isZ,pX,bnX. rewrite B3. cbn [Nat.eqb kOf isV].
   split;[exact E|]. split;[reflexivity|]. split;[reflexivity|]. split.
   + eapply vfrzX_sk;[exact E|exact F3|exact K].
   + eexists. split;[exact H|]. unfold rOK,keep,frzM,frzroom in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma end_false_k r X h q s g :
 rOK r -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N g<=64*X)%Z -> margin r X K1 h q 2 s ->
 exists a,vend s false g=Some a /\ margin r X KV h (q+3) (rN g) a.
Proof.
 intros R0 A Q [L U] F.
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & _ & -> & R).
 assert (K:kend (K1,h,q,2) false (rN g)=Some (KV,h,3+q,rN g)) by reflexivity.
 destruct (vend_mg K1 Hd q I false g m ltac:(lia) M B L
   (kend_law _ _ _ _ _ _ _ _ K R)) as (a & E & H & T).
 exists a. split;[exact E|]. split.
 - replace (q+3) with (3+q) by lia. eapply vend_sk;[exact E|exact F|exact K].
 - eexists. split;[exact H|]. unfold rOK,keep,endM,endR in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma units_k r P h q s p :
 rOK r -> 128<=P -> 1<=p<=P -> 64<=q -> q+p<=limit P ->
 margin r (p4 P) K1 h q 0 s ->
 exists d,vtrain s (dtsN p)=Some d /\ margin r (p4 P) K1 h (q+p) 2 d.
Proof.
 intros R0 L J Q U F. destruct p as [|p];[lia|].
 assert (G:(mkGc K1 0 q<=Z.of_N (6*LpF p))%Z) by exact (N2Z.is_nonneg _).
 destruct (marker_r r (p4 P) K1 h q 0 s (6*LpF p)%N R0 (big_price _ L) Q
   ltac:(discriminate) F G (proj2 (six_bound p P ltac:(lia)))) as (u & E & H).
 rewrite six_res in H. replace (q+S p) with (S q+p) by lia.
 cbn [vtrain dtsN]. rewrite E.
 exact (scale_six r P K1 h p ltac:(unfold rOK in R0;lia) L ltac:(discriminate) ltac:(lia) (S q) u ltac:(lia) ltac:(lia) H).
Qed.
Theorem frozen_entry r P Pw (b:bool) q c s g :
 let p:=2*Pw+3 in
 rOK r -> 128<=P -> p<=P -> 66<=q -> q+p+1<=limit P ->
 (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*p4 P)%Z -> bchk p g=true ->
 (BQ (q+p)<=Z.of_N (g-bneed p))%Z -> (BQ (q+p+1)<=Z.of_N (g-bneed p)<=64*p4 P)%Z ->
 (if b then (c=3 \/ c=5) /\ margin r (p4 P) K1 0 q c s else c=3 /\ margin r (p4 P) KE 1 q c s) ->
 exists a,vitemV s (Bword Pw g)=Some a /\
  (if b then margin r (p4 P) KV 1 (q+p+3) (rN (g-bneed p)) a
   else margin r (p4 P) K1 0 (q+p+3) (rN (g-bneed p)) a).
Proof.
 intros p R0 L J Q U Rm Sc G Gq Gp H.
 pose proof (big_price _ L) as X.
 assert (P1:1<=p<=P) by (unfold p in *;lia).
 destruct b.
 - destruct H as (Cc & H).
   destruct (frozen_k r _ 0 q p s g c R0 X ltac:(lia) Rm Sc G Cc H) as (a & Eq & Pw' & Bw & Next).
   cbn [Nat.eqb flipH] in Next.
   destruct (units_k r P 1 q a p R0 L P1 ltac:(lia) ltac:(lia) Next) as (d & V & Last).
   destruct (end_false_k r _ 1 (q+p) d (g-bneed p)%N R0 X ltac:(lia)
     ltac:(split;[exact Gq|exact (proj2 Gp)]) Last) as (y & O & End).
   exists y. split;[|exact End].
   cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
 - destruct H as (-> & H).
   destruct (frozen_e r _ 1 q p s g R0 X ltac:(lia) Rm Sc G H) as (a & Eq & Pw' & Bw & Next).
   cbn [Nat.eqb flipH] in Next.
   destruct (units_from r P 0 (S q) 0 a p R0 L P1 ltac:(lia) ltac:(lia) ltac:(left;reflexivity) Next) as (d & V & Last).
   destruct (end_false r _ 0 (S q+p) d (g-bneed p)%N R0 X ltac:(lia)
     ltac:(replace (S q+p) with (q+p+1) by lia;exact Gp) Last) as (y & O & End).
   exists y. split;[|replace (q+p+3) with (S q+p+2) by lia;exact End].
   cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
Qed.
End lin3v04_frozen.

Module lin3x04_pass.
Import lin3e221_loop lin3b2_rle lin3e20_zone lin3e712_rest lin3b1_jump lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_place lin3e36_res lin3e35_kap
 lin3e478_moves lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3e331_unit lin3e332_append lin3f02_site lin3e707_train lin3e112_join
 lin3f10_guard lin3f10_entry lin3f11_walk lin3f12_gap lin3e714_reserve lin3e707_cost lin3e213_train lin3e216_room lin3e123_tg lin3e131_foldw
 lin3e136_foldv lin3e731_render lin3e51_wakef lin3f14_child lin3f14_frozen lin3e714_train lin3e707_token lin3f11_child lin3f16_older lin3f17_row
 lin3e93_sweep.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Theorem gap_entryM r k b w xs g Y s :
 rOK r -> rOK (r+1) -> 3<=k -> 66<=w -> w+length xs+1<=lin3e707_train.ceiling k ->
 Forall (broad k) xs -> (p4 (PK k)<=Y)%Z -> (lin3xs6_rel.liftR r (Y) w) ->
 (p4 (P0K k)<=Z.of_N g<=64*Y)%Z ->
 leavingM r k b w s ->
 exists d,vtrain s (xs++[g])=Some d /\
 (if b then margin (r+1) Y K1 1 (w+length xs-1) (resM b xs g) d
  else margin (r+1) Y KE 0 (w+length xs+1) (resM b xs g) d).
Proof.
 intros R0 R1 K Q C Bx Yp Lf (Glo & Ghi) L.
 destruct (large_scale k K) as (A & P & H).
 assert (Y0:(64<=Y)%Z) by lia.
 assert (X0:(0<=p4 (PK k))%Z) by lia.
 assert (Bd:forall x,x<=w+length xs+1 -> (lin3e111_marg.BQ x<=p4 (P0K k))%Z).
 { intros x Hx. apply small_cost;[lia|]. unfold lin3e707_train.ceiling in C. lia. }
 assert (F:Forall (fun g=>(p4 (P0K k)<=Z.of_N g<=64*Y)%Z) (xs++[g])).
 { apply Forall_app. split.
   - revert Bx. apply Forall_impl. intros a (U & V). lia.
   - constructor;[lia|constructor]. }
 destruct b;cbn [leavingM resM] in *;unfold snugR in L.
 - pose proof (lift_reserve r _ Y _ _ _ _ _ ltac:(unfold rOK in R0;lia) X0 ltac:(lia) Lf L) as L1.
   destruct xs as [|x xs].
   + cbn [app length vtrain] in *.
     destruct (lin3f10_guard.unwrap_r (r+1) Y 0 w s g R1 Y0 ltac:(clear - Q;lia) L1
       ltac:(pose proof (Bd w ltac:(clear;lia));(clear - Glo H0;lia)) Ghi) as (a & E & M).
     exists a. rewrite E. split;[reflexivity|]. replace (w+0-1) with (w-1) by lia. exact M.
   + cbn [app length] in *. inversion F as [|? ? (Lo & Hi) T];subst.
     destruct (lin3f10_guard.unwrap_r (r+1) Y 0 w s x R1 Y0 ltac:(lia) L1
       ltac:(pose proof (Bd w ltac:(lia));lia) Hi) as (a & E & M).
     change (lin3e105_skel.flipH 0) with 1 in M. change (if Nat.eqb 0 1 then w else w-1) with (w-1) in M.
     destruct (lin3i39_walk.markers_Y (r+1) Y K1 1 (p4 (P0K k)) xs g R1 Y0 ltac:(discriminate) (w-1) _ a ltac:(lia)
       ltac:(intros y Hy;apply Bd;lia) T M) as (d & V & D).
     exists d. cbn [vtrain]. rewrite E. split;[exact V|].
     replace (w+S (length xs)-1) with (w-1+length xs+1) by lia. exact D.
 - pose proof (lift_reserve r _ Y _ _ _ _ _ ltac:(unfold rOK in R0;(clear - R0;lia)) X0 ltac:(clear - Y0;lia) Lf L) as L1.
   destruct (lin3i39_walk.markers_Y (r+1) Y KE 0 (p4 (P0K k)) xs g R1 Y0 ltac:(discriminate) w _ s ltac:(lia)
     ltac:(intros y Hy;apply Bd;lia) F L1) as (d & V & D).
   exists d;auto.
Qed.
Theorem frozen_entryM r P Pw (b:bool) q c s g :
 let p:=2*Pw+3 in
 rOK r -> 128<=P -> p<=P -> 66<=q -> q+p+1<=limit P ->
 (lin3e111_marg.BQ q<=Z.of_N (6*lin3b1_jump.LpN p))%Z -> (Z.of_N (6*lin3b1_jump.LpN p)+40<=32*p4 P)%Z -> bchk p g=true ->
 (lin3e111_marg.BQ (q+p)<=Z.of_N (g-bneed p))%Z -> (lin3e111_marg.BQ (q+p+1)<=Z.of_N (g-bneed p)<=64*p4 P)%Z ->
 (if b then (c=3 \/ c=5) /\ margin r (p4 P) K1 1 q c s else c=3 /\ margin r (p4 P) KE 0 q c s) ->
 exists a,vitemV s (Bword Pw g)=Some a /\
  (if b then margin r (p4 P) KV 0 (q+p+4) (lin3e105_skel.rN (g-bneed p)) a
   else margin r (p4 P) K1 1 (q+p+2) (lin3e105_skel.rN (g-bneed p)) a).
Proof.
 intros p R0 L J Q U Rm Sc G Gq Gp H.
 pose proof (big_price _ L) as X.
 assert (P1:1<=p<=P) by (unfold p in *;lia).
 destruct b.
 - destruct H as (Cc & H).
   destruct (lin3v04_frozen.frozen_k r _ 1 q p s g c R0 X ltac:(lia) Rm Sc G Cc H) as (a & Eq & Pw' & Bw & Next).
   cbn [Nat.eqb lin3e105_skel.flipH] in Next.
   destruct (lin3v04_frozen.units_k r P 0 (S q) a p R0 L P1 ltac:(lia) ltac:(lia) Next) as (d & V & Last).
   destruct (lin3v04_frozen.end_false_k r _ 0 (S q+p) d (g-bneed p)%N R0 X ltac:(lia)
     ltac:(split;[replace (S q+p) with (q+p+1) by lia;exact (proj1 Gp)|exact (proj2 Gp)]) Last) as (y & O & End).
   exists y. split;[|replace (q+p+4) with (S q+p+3) by lia;exact End].
   cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
 - destruct H as (-> & H).
   exact (frozen_word r P Pw true q s g R0 L J ltac:(lia) ltac:(fold p;lia) Rm Sc G
     (conj Gq (proj2 Gp)) H).
Qed.
Theorem child_entered n h a t g R Fb :
 let m:=S n in let k:=level n in let u:=turnsLeft m h in let b:=lastSide false u in
 7<=k -> k mod 4=0 ->
 seriesW k g t (tailSeed m+1) u (trlO k (i0K k+(a-2)) t g [] (finalPlan n h)) ->
 1<=t -> 4<=u -> 2*t+2*u<=cntA m false+2 -> (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z ->
 exists d w c obj len,
  lin3f79_base.StepOKL (scE m Fb) obj len d /\
  (if b then margin 18 (p4 (upperP k)) K1 1 w c d else margin 18 (p4 (upperP k)) KE 0 w c d) /\
  (c=lin3e105_skel.rN g \/ b=true /\ c=4+lin3e105_skel.rN g mod 2) /\
  w+2=PK k+4+u*(PK k+3)+t+(if b then 0 else 1) /\
  incoming m (tailSeed m+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den R 0inf).
Proof.
 intros m k u b K7 K4 Ser T1 U4 Sm Pay Cap.
 destruct (four_single n K4) as (Ev & Lc). fold m in Ev,Lc.
 pose proof (count_small n) as Cs. fold m k in Cs.
 assert (K:3<=k) by lia.
 destruct (child_entry m Fb ltac:(unfold k,level in K7;unfold m;lia) Ev Lc) as (d0 & P & D0).
 change (S m+2) with k in P,D0.
 assert (Ts:tailSeed m=1) by (unfold tailSeed;rewrite Ev,Lc;reflexivity).
 rewrite Ts in *.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (R0:rOK 17) by (unfold rOK;lia).
 assert (R1:rOK (17+1)) by (unfold rOK;lia).
 assert (OM:offM false u=if b then 2 else 1).
 { unfold b,lastSide,offM. destruct (Nat.even u);reflexivity. }
 assert (C:PK k+4+u*(PK k+3)+t+1+offM false u<=lin3e707_train.ceiling k+(1+1)).
 { rewrite OM. unfold PK,lin3e707_train.ceiling. rewrite Nat.pow_2_r.
   assert (H:u<=P0K k) by lia. assert (t<=P0K k) by lia.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) H). destruct b;(clear - Big Cs H1 OM Sm U4 k m u;nia). }
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Tb:t<=P0K k) by lia. assert (PKe:PK k=2*P0K k+2) by reflexivity.
 destruct (lin3x04_series.series_walkT 17 k g t _ u _ R0 K Ser false (PK k+4) d0
   ltac:(unfold PK;(clear - Big k;lia)) ltac:(destruct b;(clear - C k u;lia)) D0) as (d1 & w & xs & obj & len & Step & Lv & W0 & Bx & _ & I & Eq).
 fold b in Lv. rewrite OM in I.
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z) by (apply compare_p4;unfold upperP,Pnx;lia).
 pose proof (proj1 (proj1 (last_gap k K))) as Glo.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 rewrite OM in W0.
 destruct (gap_entryM 17 k b w xs g (p4 (upperP k)) d1 R0 R1 K ltac:(destruct b;(clear - Big PKe U4 UPe W0 k m u;lia)) ltac:(destruct b;(clear - C I OM k u;lia)) Bx Up
   (lift_ok 17 (upperP k) w R0 ltac:(destruct b;(clear - Big Mu4 PKe U4 UPe W0 k m u;lia))) ltac:(clear - Cap Glo Pay k;lia) Lv) as (e & V & Me).
 change (17+1)%Z with 18%Z in Me.
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vtrainC_okL _ _ _ P)
   (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Step (lin3f79_base.vtrainC_okL _ _ _ V))) as Run.
 exists e,(if b then w+length xs-1 else w+length xs+1),(resM b xs g). do 2 eexists. split;[exact Run|].
 split;[destruct b;exact Me|].
 split;[unfold resM;destruct b;[destruct xs|];auto|].
 split;[destruct b;(clear - Big I PKe U4 UPe W0 k m u;lia)|].
 assert (J:finalPlan n h<>[]).
 { unfold finalPlan. intro X. apply (f_equal (@length _)) in X.
   rewrite plan_length in X. discriminate. }
 unfold incoming,rearRuns. fold k. change (S m+2) with k.
 rewrite (reset_G k g _ J). rewrite (Eq R),!markers. reflexivity.
Qed.
Inductive exitKind := XE | XK | XV.
Definition exitAt (x:exitKind) mg Y w c :=
 match x with XE=>margin mg Y KE 0 w c | XK=>margin mg Y K1 1 w c | XV=>margin mg Y KV 0 w c end.
Definition exitF (x:exitKind) := match x with XK=>true | _=>false end.
Theorem older_front k q rear x w c s :
 let P:=upperP k in let L:=length (previousGaps k q) in
 7<=k -> 0<L -> 64<=w -> w+L<=limit P ->
 (x=XV -> c=3) ->
 exitAt x 18 (p4 P) w c s ->
 exists e obj len,lin3f79_base.StepOKL s obj len e /\
  rowAt 19 P (exitF x) (w+L-(match x with XV=>1 | _=>0 end)) 3 e /\
  den (trailRuns (previousGaps k q) rear) 0inf=obj (den rear 0inf).
Proof.
 intros P L K7 Pos Q Lim Cc M0.
 destruct (large_scale k ltac:(lia)) as (Big & _).
 assert (P128:128<=P) by (unfold P,upperP,Pnx,PK;(clear - Big;lia)).
 pose proof (four_pos P) as Fp.
 assert (Y64:(64<=p4 P)%Z) by (apply big_price;exact P128).
 assert (R19:rOK 19) by (unfold rOK;lia).
 assert (M:exitAt x 19 (p4 P) w c s).
 { destruct x;exact (lin3i06_rear.margin_mono 18 19 (p4 P) _ _ _ _ _ ltac:(lia) ltac:(lia) M0). }
 destruct (lin3e715_saved.saved_gaps k q (PeanoNat.Nat.lt_le_incl _ _ K7)) as (_ & Tg). change (upperP k) with P in Tg.
 unfold L in *. destruct (previousGaps k q) as [|g0 gs];[cbn [length] in Pos;lia|].
 pose proof (Forall_inv Tg) as ((Lo & Hi) & R3). pose proof (Forall_inv_tail Tg) as Tg2.
 cbn [length] in Lim.
 pose proof (small_cost P w P128 ltac:(unfold limit in Lim;(clear - Lim P;lia))) as Sc.
 assert (Tail:exists e,vtrain s (g0::gs)=Some e /\
   rowAt 19 P (exitF x) (w+S (length gs)-(match x with XV=>1 | _=>0 end)) 3 e).
 { assert (Any:forall f:bool,margin 19 (p4 P) (rowK f) (rowH f) w c s -> exists e,vtrain s (g0::gs)=Some e /\ rowAt 19 P f (w+S (length gs)) 3 e).
   { intros f M1. assert (Jk:rowK f<>KV) by (destruct f;discriminate).
     destruct (lin3e714_train.scale_marker 19 P _ _ w c s g0 ltac:(lia) P128 ltac:(lia) Jk M1 (conj Lo Hi)) as (d & Vd & Md). rewrite R3 in Md.
     destruct (tagged_train 19 P _ _ gs ltac:(lia) P128 Jk Tg2 (S w) d ltac:(lia) ltac:(lia) Md) as (e & E & Me).
     exists e. split;[cbn [vtrain];rewrite Vd;exact E|]. replace (w+S (length gs)) with (S w+length gs) by (clear;lia). exact Me. }
   destruct x;cbn [exitAt exitF] in *;[rewrite Nat.sub_0_r;exact (Any false M)|rewrite Nat.sub_0_r;exact (Any true M)|].
   - rewrite (Cc eq_refl) in M.
     destruct (lin3i05_turn.turn_v 19 (p4 P) 0 w s g0 R19 Y64 Q M ltac:(lia) Hi) as (d & Vd & Md).
     rewrite R3 in Md.
     destruct (tagged_train 19 P KE 0 gs ltac:(lia) P128 ltac:(discriminate) Tg2 w d Q ltac:(lia) Md) as (e & E & Me).
     exists e. split;[cbn [vtrain];rewrite Vd;exact E|].
     replace (w+S (length gs)-1) with (w+length gs) by lia. exact Me. }
 destruct Tail as (e & E & Me).
 exists e. do 2 eexists. split;[exact (lin3f79_base.vtrainC_okL _ _ _ E)|]. split;[exact Me|].
 rewrite trailRuns_den,markers. reflexivity.
Qed.
End lin3x04_pass.

Module lin3v04_series.
Import lin3e221_loop lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e221_full lin3e221_blocks lin3e308_test lin3e368_origin lin3e36_res
 lin3e92_inv lin3e83_law lin3e700_space lin3e92_crossz lin3f01_enter lin3e478_moves lin3e705_end lin3e705_price lin3f01_tight lin3f11_walk
 lin3f11_trail lin3e308_gate lin3f01_site.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Theorem merge_series n q g :
 let k:=level n in let m:=S n in let i:=20+8*(q+2) in let t:=S (3+2*(q+2)) in
 let h:=18+4*q+2 in let a:=trailIndex k h in let u:=turnsLeft m h in
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 enables k (i+2) t -> ~mergeOK k (i+2) t -> (L6K k<=g)%N ->
 seriesW k g t (tailSeed m+1) u (trlO k (i0K k+(a-2)) t g [] (plan k (tailOffset m) (u-1))) /\
 1<=u /\ 2*t+2*u<=cntA m false+2 /\ 4<=a /\ firstIndex false h=i0K k+a /\ 2*h+4<=cntA m false.
Proof.
 intros k m i0 t h a u Room Count [_ En] NoPay Pay.
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & _).
 fold k in K,J,E,I0,F.
 destruct (index_facts k (18+4*q) 2 I0) as (_ & A4 & X & Ei & Ea).
 fold h a in A4,X,Ei,Ea.
 pose proof (four_valid _ _ _ E) as V0. rewrite J in V0.
 assert (V:valOKh k (i0+2) (2+t)) by (apply V0;unfold t;lia).
 assert (Ej:i0K k+(a-2)=i0+2) by (unfold i0;lia).
 assert (Exp:expOK (i0K k+(a-2)) (2+t)).
 { rewrite Ej. exact (valOKh_exp k K _ _ V). }
 assert (P160:(2^pK k<=160*Yq k (i0K k+(a-2)) (2+t))%Z).
 { rewrite Ej. pose proof (proj2 (merge_amount k (i0+2) t K V)) as M.
   unfold lin3e308_gate.amount in M.
   destruct (Z_lt_le_dec (160*Yq k (i0+2) (2+t)) (2^pK k)) as [Lt|Le];[exfalso;exact (NoPay (M Lt))|exact Le]. }
 rewrite <-Ej in En.
 assert (N:2*h+4<=cntA m false) by (unfold h;lia).
 assert (M:m+3=k) by (unfold m,k,level;(clear;lia)).
 destruct (turns_spec m h N) as (Up & L).
 fold u in Up,L.
 assert (Z:cntA m false=i0K k+a+2*u+leftCount m)
   by (unfold firstIndex,origin in X;lia).
 assert (T1:1<=t) by (unfold t;(clear - A4 a;lia)).
 assert (Sm:2*t+2*u<=cntA m false+2) by (unfold t,h in *;lia).
 set (i:=i0K k+(a-2)) in *.
 pose proof (align_last m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_cases m) as (B & D). rewrite M in D.
 assert (Pos:(0<2^pK k)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 split;[|split;[exact Up|split;[exact Sm|split;[exact A4|split;[exact X|exact N]]]]].
 clearbody u. destruct u as [|v];[lia|]. replace (S v-1) with v by (clear - A4 a;lia).
 assert (Tight:(2^pK k<=1280*Yq k i (2+t))%Z) by lia.
 pose proof (count_tight k i t _ _ v B D Exp H Tight) as Ct.
 assert (Sl:firstCount k (tailOffset m) (tailSeed m) v+2<=t).
 { unfold firstCount. exact (count_room k i t _ _ v B D T1 Exp H P160). }
 assert (Ex1:expOK i (t+1)) by (unfold expOK in *;(clear - A4 Ei I0 J T1 a i k t;lia)).
 assert (C:(capK k<=tokJ k i (t+1))%Z).
 { assert (E2:(0<=lin3e134_tok.expZ i (2+t))%Z) by (unfold lin3e134_tok.expZ,expOK in *;lia).
   pose proof (proj1 (lin3e134_tok.cross_Y k ltac:(clear - K k;lia) i (2+t) ltac:(clear - T1 t;lia) E2) En) as Y2.
   pose proof (lin3e134_tok.Yq_j1 k K i (t+1) ltac:(clear - T1 t;lia)
     ltac:(unfold lin3e134_tok.expZ,expOK in *;(clear - A4 Ei I0 J T1 a i k t;lia))) as J1.
   apply (proj2 (lin3e134_tok.cross_Y k ltac:(clear - K k;lia) i (t+1) ltac:(clear - T1 t;lia)
     ltac:(unfold lin3e134_tok.expZ,expOK in *;(clear - Ex1 i t;lia)))).
   replace (S (t+1)) with (2+t) in J1 by (clear - t;lia). lia. }
 exact (plan_seriesW k _ _ v i t g K B D Ct (or_introl Sl) H Ex1 Pay C).
Qed.
End lin3v04_series.

Module lin3v04_pass.
Import lin3e221_loop lin3b2_rle lin3e37_lean lin3e137_cnt lin3e221_full lin3e221_blocks lin3e35_kap lin3e700_space lin3f01_enter lin3e705_end
 lin3e331_unit lin3e707_train lin3f10_guard lin3e213_train lin3e216_room lin3f14_child lin3e709_walk lin3e714_reserve lin3e707_token lin3e707_cost
 lin3e223_place lin3e20_zone lin3h96_series lin3h94_fold lin3i03_meter lin3i03_walk lin3i03_lead lin3i39_walk lin3e731_render lin3e136_foldv
 lin3e51_wakef lin3e17_law lin3v04_frozen lin3v04_series lin3e93_sweep.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Definition mergedR Y (b:bool) q c :=
 if b then margin 9 Y KV 1 q c else margin 9 Y K1 0 q c.
Theorem merge_trailS n q Fb g cr R Rr :
 let ka:=level n in let m:=S n in let i:=20+8*(q+2) in let d:=3+2*(q+2) in
 let h:=18+4*q+2 in let a:=trailIndex ka h in let u:=turnsLeft m h in
 let b:=Nat.even u in let p:=2*PK ka+3 in
 Nat.even m=true -> leftCount m=1 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 enables ka (i+2) (S d) -> ~mergeOK ka (i+2) (S d) ->
 4<=u -> (L6K ka<=g)%N -> (Z.of_N g<=64*p4 (upperP ka))%Z -> lin3e105_skel.rN g=3 ->
 bchk p cr=true -> (p4 (upperP ka)<=Z.of_N (cr-bneed p)<=64*p4 (upperP ka))%Z ->
 den R 0inf=itemV (Bword (PK ka) cr) (den Rr 0inf) ->
 forall d0,frontP m Fb d0 ->
 exists obj len e,StepM d0 obj len e /\
  mergedR (p4 (upperP ka)) b (3*PK ka+10+u*(PK ka+3)+S d) (lin3e105_skel.rN (cr-bneed p)) e /\
  den (rearRunsO false n h a (S d) g R) 0inf=obj (den Rr 0inf).
Proof.
 intros ka m i d h a u b p Ev Lc Room Count En Bad U4 Pay Cap Res Bc (Clo & Chi) HR d0 [P D0].
 change (S m+2) with ka in D0.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (merge_series n q g Room Count En Bad Pay) as (Ser & U1 & Sm & _).
 fold ka m i d h a u in Ser,Sm.
 pose proof (count_smallO false n) as Cs. fold m ka in Cs.
 assert (Ts:tailSeed m=2) by (unfold tailSeed;rewrite Ev,Lc;reflexivity).
 rewrite Ts in Ser.
 destruct (large_scale ka K) as (Big & B1 & B2).
 assert (R8:rOK 8) by (unfold rOK;lia).
 assert (R9:rOK (8+1)) by (unfold rOK;lia).
 assert (Ub:u<=P0K ka) by (clear - Big Cs Sm d h ka m u; lia). assert (Tb:S d<=P0K ka) by lia.
 assert (PKe:PK ka=2*P0K ka+2) by reflexivity.
 assert (Mu:u*(PK ka+3)<=P0K ka*(2*P0K ka+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K ka+2+3) Ub). (clear - H ka u; lia). }
 assert (Cl:lin3e707_train.ceiling ka=16*(P0K ka*P0K ka)+128*P0K ka+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. clear - ka;lia. }
 assert (Sq:211*P0K ka<=P0K ka*P0K ka) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K ka*(2*P0K ka+5)=2*(P0K ka*P0K ka)+5*P0K ka) by (clear - ka;lia).
 assert (Mu4:4*(PK ka+3)<=u*(PK ka+3)) by (apply Nat.mul_le_mono_r;exact U4).
 pose proof (snug_r _ _ _ _ _ _ D0) as D1.
 destruct (series_walkR 8 ka g (S d) _ u _ R8 K Ser false (PK ka+7) d0
   ltac:(lia) ltac:((clear - Big Cl Count Cs Mu PKe d ka m u; lia)) D1) as (d1 & w1 & xs & obj & len & Step & Lv & W0 & Bx & _ & I & Eq).
 change (lastSide false u) with b in Lv,I.
 assert (Up:(p4 (PK ka)<=p4 (upperP ka))%Z).
 { apply compare_p4. unfold upperP,Pnx. (clear - Big PKe ka; lia). }
 pose proof (proj1 (proj1 (last_gap ka K))) as Glo.
 assert (UPe:upperP ka=4*PK ka+8) by (unfold upperP,Pnx;(clear - ka; lia)).
 destruct (gap_entryR 8 ka b w1 xs g (p4 (upperP ka)) d1 R8 R9 K ltac:(clear - Big PKe U4 UPe W0 h ka m u;lia) ltac:(destruct b;(clear - Big Cl Count Cs I Mu PKe UPe d ka m u; lia)) Bx Up
   (lift_ok 8 (upperP ka) w1 R8 ltac:((clear - Big Mu4 PKe U4 UPe W0 h ka m u; lia)))
   ltac:((clear - B1 B2 Cap Clo Glo Pay Up ka p; lia)) Lv) as (e1 & V4 & Me).
 set (qe:=w1+length xs+(if b then 0 else 1)) in *.
 assert (Qe:qe+3=PK ka+7+u*(PK ka+3)+S d) by (unfold qe;destruct b;(clear - B1 B2 Clo I Up d ka p u; lia)).
 set (c:=resE b xs g) in *.
 assert (Hc:if b then (c=3 \/ c=5) /\ margin 9 (p4 (upperP ka)) K1 0 qe c e1
            else c=3 /\ margin 9 (p4 (upperP ka)) KE 1 qe c e1).
 { unfold c,resE,entryR in *. rewrite Res in *. destruct b;[split;[destruct xs;auto|exact Me]|split;[reflexivity|exact Me]]. }
 assert (Lim:qe+p+1<=lin3e714_train.limit (upperP ka)).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe. unfold p. rewrite PKe in *. (clear - Big Cl Count Cs Mu Mu4 Qe Sm Sq U4 d h ka m qe u; nia). }
 assert (Qc:qe+p+1<=(4*P0K ka+16)^2).
 { rewrite Nat.pow_2_r. unfold p. rewrite PKe in *. (clear - Big Cl Count Cs Lim Mu PKe Qe Sq UPe d h ka m p qe u; nia). }
 pose proof (small_cost (P0K ka) qe ltac:(clear - Big ka;lia) ltac:(clear - Big PKe Qc ka p qe;lia)) as V0.
 pose proof (small_cost (P0K ka) (qe+p) ltac:(clear - Big ka;lia) ltac:(clear - Qc ka p qe;lia)) as V1.
 pose proof (small_cost (P0K ka) (qe+p+1) ltac:(clear - Big ka;lia) ltac:(clear - Qc ka p qe;lia)) as V2.
 pose proof (LpN_Z p) as Lz. rewrite <-p4_eq,fourS in Lz.
 pose proof (compare_p4 (P0K ka) p ltac:(unfold p;lia)) as Cp.
 pose proof (compare_p4 p (upperP ka) ltac:(unfold p;(clear - Big PKe UPe ka;lia))) as Cu.
 destruct (frozen_entry 9 (upperP ka) (PK ka) b qe c e1 cr
   ltac:(unfold rOK;(clear;lia)) ltac:(clear - Big PKe UPe ka;lia) ltac:(fold p;(clear - Big PKe UPe ka p;lia)) ltac:((clear - Big PKe Qe U4 W0 b d h ka m qe u; lia)) ltac:(fold p;exact Lim)
   ltac:(fold p;(clear - B1 B2 Clo Cp Lz Up V0 ka p qe;lia)) ltac:(fold p;(clear - B1 B2 Cu Lz Up ka p;lia)) Bc ltac:(fold p;(clear - B1 B2 Clo Up V1 ka p qe;lia)) ltac:(fold p;(clear - B1 B2 Chi Clo Up V2 ka p qe;lia)) Hc) as (e & E & Mf).
 fold p in Mf.
 pose proof (StepM_trans _ _ _ _ _ _ _ Step
   (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V4) (vitemVM_ok _ _ _ E))) as Run.
 do 2 eexists. exists e.
 split;[exact Run|]. split.
 - unfold mergedR. replace (3*PK ka+10+u*(PK ka+3)+S d) with (qe+p+3) by (unfold p;(clear - Qe d ka qe u;lia)).
   destruct b;exact Mf.
 - symmetry. cbv beta. rewrite <-HR,<-markers,<-(Eq R). reflexivity.
Qed.
End lin3v04_pass.

Module lin3v07_marg.
Import Individual62 lin3b1_jump lin3e0_fastphi lin3e17_val lin3e51_wakef lin3e105_skel lin3e107_sweep lin3e107_cfold lin3e111_int lin3e707_train
 lin3e714_reserve lin3e714_train lin3e131_foldw lin3e111_marg lin3e123_tg lin3f10_guard lin3f14_frozen lin3e82_word lin3e126_foldz lin3e111_conv
 lin3e758_cash lin3e758_atom lin3e758_cost lin3e758_width lin3e758_floor lin3e758_ice lin3e683_rank lin3i03_meter lin3v07_cell lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque vfrzX vmk vend frz1F p4.
Lemma mk2_bound q : 2<=q ->
 (0<=mk2Z (2*Z.of_nat q) (Z.of_nat q) /\ 0<=mk2Z (2*Z.of_nat q+1) (Z.of_nat q) /\
  4*(mk2Z (2*Z.of_nat q) (Z.of_nat q)+1)+32*Z.of_nat q+46<=BQ q /\
  4*(mk2Z (2*Z.of_nat q+1) (Z.of_nat q)+1)+32*Z.of_nat q+46<=BQ q)%Z.
Proof.
 intro H. unfold BQ. cbv zeta. polys q.
 set (z:=Z.of_nat q) in *. assert (Z2:(2<=z)%Z) by (unfold z;lia).
 set (a:=(z*z)%Z). set (b:=(a*z)%Z). set (c:=(b*z)%Z).
 assert (A:(2*z<=a)%Z) by (unfold a;nia). assert (B:(2*a<=b)%Z) by (unfold b;nia).
 assert (C:(2*b<=c)%Z) by (unfold c;nia).
 assert (M:(64*c<=mvnZ (2*z) z)%Z).
 { replace (mvnZ (2*z) z) with (64*c+192*b+240*a+148*z+34)%Z
     by (unfold mvnZ,c,b,a;ring). lia. }
 assert (E1:(mk2Z (2*z) z=32*b+120*a+204*z+184)%Z) by (unfold mk2Z,b,a;ring).
 assert (E2:(mk2Z (2*z+1) z=32*b+152*a+296*z+290)%Z) by (unfold mk2Z,b,a;ring).
 rewrite E1,E2. repeat split;lia.
Qed.
Lemma frz2F_mg Hd q Iv pm m :
 2<=q -> Mg (K1,Hd,q,Iv) m -> (BQ q<=m)%Z -> (BQ q<=Z.of_N (6*LpN pm))%Z ->
 exists s',frz2F Hd q Iv pm=Some s' /\
  (Mg s' (4*m-Z.of_N (6*LpN pm)-40) /\ zl s'=4*zl (K1,Hd,q,Iv))%Z.
Proof.
 intros Hq HM Hm Hh.
 destruct (mk2_bound q Hq) as (V1 & V3 & V2 & V4).
 pose proof (p4S' q) as PS. pose proof (p4_pos q) as PP.
 assert (BL:bres Iv<4) by (unfold bres;lia).
 unfold frz2F. unfold lval. generalize dependent (Z.of_N (6*LpN pm)). intros room Hh.
 generalize dependent (mk2Z (2*Z.of_nat q) (Z.of_nat q)).
 generalize dependent (mk2Z (2*Z.of_nat q+1) (Z.of_nat q)). intros v2 V3 V4 v1 V1 V2.
 generalize dependent (BQ q). intros bq Hm Hh V4 V2.
 destruct Hd as [|hd [|hd2 Hd]];cbn [Mg] in HM;[| |contradiction].
 - cbn [hv]. destruct HM as [HM|HM];fin_mg2.
 - destruct HM as [Hhd HM]. cbn [hv]. destruct hd as [|[|hd]];[| |lia];fin_mg2.
Qed.
Lemma frz2F_sk Hd q Iv pm s' : frz2F Hd q Iv pm=Some s' -> hok Hd=true ->
 fits s' (KE,length Hd,S q,1).
Proof.
 intros HV HH. unfold frz2F in HV. pose proof (LpN_m4 pm) as LM.
 destruct Hd as [|hd [|hd2 Hd]];[| |discriminate HH];ifs HV;apply Some_inj in HV;subst s';
  unfold fits,bokP;cbn [length];
  (split;[reflexivity|]);(split;[reflexivity|]);(split;[reflexivity|]);left;(split;[(clear;lia)|]);
  unfold bres in *;generalize dependent (p4 q);generalize dependent (LpN pm);intros;(clear - LM;lia).
Qed.
Local Opaque BQ.
Lemma even_k r X h q p s g c :
 rOK r -> (64<=X)%Z -> 64<=q ->
 (BQ q<=Z.of_N (6*LpN (p-1)))%Z -> (Z.of_N (6*LpN (p-1))+40<=32*X)%Z ->
 bchkG p g=true -> c=0 \/ c=2 \/ c=4 -> margin r X K1 h q c s ->
 exists a,vfrzE s p g=Some a /\ margin r X KE h (S q) 1 a.
Proof.
 intros R0 A Q L U G Cc F.
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & Len & -> & R).
 assert (BL:bres I<4) by (unfold bres;lia).
 assert (B02:Nat.even (bres I)=true).
 { unfold bokP in R. destruct (bres I) as [|[|[|[|b]]]];try reflexivity;exfalso;lia. }
 destruct (frz2F_mg Hd q I (p-1) m ltac:(lia) M B L) as (a & E & H & T).
 assert (HH:hok Hd=true).
 { destruct Hd as [|hd [|hd2 Hd]];cbn [Mg] in M;[reflexivity| |contradiction].
   cbn [hok]. apply Nat.leb_le. lia. }
 exists a. unfold vfrzE. rewrite B02,G. split;[exact E|]. split.
 - pose proof (frz2F_sk _ _ _ _ _ E HH) as Fi. rewrite Len in Fi. exact Fi.
 - eexists. split;[exact H|]. unfold rOK,keep in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma units_one r P h q s p :
 rOK r -> 128<=P -> p<=P -> 64<=q -> q+p<=limit P ->
 margin r (p4 P) KE h q 1 s ->
 exists d,vtrain s (dtsN p)=Some d /\ margin r (p4 P) KE h (q+p) (if Nat.eqb p 0 then 1 else 2) d.
Proof.
 intros R0 L J Q U F. destruct p as [|p].
 { exists s. split;[reflexivity|]. rewrite Nat.add_0_r. exact F. }
 assert (G:(mkGc KE 1 q<=Z.of_N (6*LpF p))%Z) by exact (N2Z.is_nonneg _).
 destruct (marker_r r (p4 P) KE h q 1 s (6*LpF p)%N R0 (big_price _ L) Q
   ltac:(discriminate) F G (proj2 (six_bound p P ltac:(lia)))) as (u & E & H).
 rewrite six_res in H. replace (q+S p) with (S q+p) by lia.
 cbn [vtrain dtsN Nat.eqb]. rewrite E.
 exact (scale_six r P KE h p ltac:(unfold rOK in R0;lia) L ltac:(discriminate) ltac:(lia) (S q) u ltac:(lia) ltac:(lia) H).
Qed.
Definition vshort (s:sst) (p:nat) (g:N) : option sst :=
 match vfrzE s p g with
 | Some u => match vtrain u (dtsN (p-1)) with
             | Some v => vend v false (g-bneedG p)
             | None => None end
 | None => None end.
Theorem short_word r P p h q c s g :
 rOK r -> 128<=P -> 3<=p<=P -> 66<=q -> q+p+1<=limit P ->
 (BQ q<=Z.of_N (6*LpN (p-1)))%Z -> (Z.of_N (6*LpN (p-1))+40<=32*p4 P)%Z -> bchkG p g=true ->
 (BQ (q+p)<=Z.of_N (g-bneedG p)<=64*p4 P)%Z ->
 c=0 \/ c=2 \/ c=4 -> margin r (p4 P) K1 h q c s ->
 exists a,vshort s p g=Some a /\ margin r (p4 P) K1 h (q+p+2) (rN (g-bneedG p)) a.
Proof.
 intros R0 L J Q U Rm Sc G Gp Cc H.
 pose proof (big_price _ L) as X.
 destruct (even_k r _ h q p s g c R0 X ltac:(lia) Rm Sc G Cc H) as (a & Eq & Next).
 destruct (units_one r P h (S q) a (p-1) R0 L ltac:(lia) ltac:(lia) ltac:(lia) Next) as (d & V & Last).
 replace (Nat.eqb (p-1) 0) with false in Last by (symmetry;apply Nat.eqb_neq;lia).
 replace (S q+(p-1)) with (q+p) in Last by lia.
 destruct (end_false r _ h (q+p) d (g-bneedG p)%N R0 X ltac:(lia) Gp Last) as (y & O & End).
 exists y. split;[|exact End]. unfold vshort. rewrite Eq,V. exact O.
Qed.
Theorem short_motion s p g a : vshort s p g=Some a ->
 StepM s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a.
Proof.
 unfold vshort. intro H.
 destruct (vfrzE s p g) as [u|] eqn:E1;[|discriminate].
 destruct (vtrain u (dtsN (p-1))) as [v|] eqn:E2;[|discriminate].
 assert (OK:StepOKC s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a).
 { pose proof (StepOKC_trans u _ _ v _ _ a (vtrainC_ok (dtsN (p-1)) u v E2) (vendC_ok v false (g-bneedG p) a H)) as B.
   intros W G HR l n r. destruct (vfrzE_ok s p g u E1 W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
   destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & Q2). exists W2,G2,n2. split;[exact HR2|]. split.
   - eapply evstep_trans;[exact R1|exact R2].
   - rewrite fbL_len in Q1. change (length (endc false)) with 14 in Q2. lia. }
 split;[exact OK|]. intro A.
 assert (U:valid u).
 { destruct A as (W & G & R). destruct (vfrzE_ok s p g u E1 W G R 0inf 0 0inf)
   as (X & Y & n & Rep0 & _). exists X,Y. exact Rep0. }
 pose proof (train_rank _ _ _ E2) as T. rewrite dtsN_length in T.
 pose proof (end_rank _ _ _ _ H) as ER.
 assert (WK:rank s<=rank u<=rank s+2 /\ canStart s /\ 3<=p).
 { clear -E1. destruct s as [[[k hd] q] I]. unfold vfrzE in E1. destruct k;try discriminate E1.
   destruct (Nat.even (bres I));[|discriminate]. destruct (bchkG p g) eqn:CB;[|discriminate].
   destruct (bchkG_ok p g CB) as (P3 & _). unfold frz2F in E1. split;[|split;[|exact P3]].
   - destruct hd as [|x [|y hd]];price_branches E1.
   - destruct hd as [|x [|y hd]];lower_cases E1. }
 destruct WK as (WK & FL & P3).
 pose proof (word_price (K1,[],0,(-2)%Z) p g) as WP.
 change (bnW (K1,[],0,(-2)%Z) p) with (bneedG p) in WP.
 exact (frozen_cost s p (g-bneedG p)%N _ v a A FL ltac:(lia) ltac:(lia)
   ltac:(lia) (end_atom _ _ _ _ (train_paid _ _ _ U E2) H) WP).
Qed.
End lin3v07_marg.
