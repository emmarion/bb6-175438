(* lin3xs6_z_x04_pass: lin3x04_pass WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x04_pass. *)
From BusyCoq Require Individual62.
From L3 Require lin3b1_jump lin3b2_rle lin3e105_skel lin3e108_l1s lin3e111_marg lin3e112_join lin3e123_tg lin3e131_foldw lin3e136_foldv lin3e137_cnt lin3e20_zone lin3e213_train lin3e216_room lin3e221_loop lin3e223_place lin3e331_unit lin3e332_append lin3e35_kap lin3e36_res lin3e37_lean lin3e478_moves lin3e51_wakef lin3e705_end lin3e706_join lin3e706_single lin3e707_cost lin3e707_token lin3e707_train lin3e709_walk lin3e712_rest lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e731_render lin3e93_sweep lin3f02_site lin3f10_entry lin3xs6_z_f10_entry lin3f10_guard lin3xs6_z_f10_guard lin3f11_child lin3f11_walk lin3xs6_z_f11_walk lin3f12_gap lin3xs6_z_f12_gap lin3f14_child lin3xs6_z_f14_child lin3f14_frozen lin3xs6_z_f14_frozen lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3f79_base lin3i05_turn lin3xs6_z_i05_turn lin3i06_rear lin3xs6_z_i06_rear lin3i39_walk lin3xs6_z_i39_walk lin3v04_frozen lin3xs6_z_v04_frozen lin3x04_series lin3xs6_z_x04_series.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e712_rest lin3b1_jump lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_place lin3e36_res lin3e35_kap lin3e705_end lin3e93_sweep.
From L3 Require Import lin3e478_moves lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3e331_unit lin3e332_append lin3f02_site lin3e707_train lin3e112_join lin3f10_guard lin3xs6_z_f10_guard lin3f10_entry lin3xs6_z_f10_entry lin3f11_walk lin3xs6_z_f11_walk lin3f12_gap lin3xs6_z_f12_gap lin3e714_reserve lin3xs6_z_e714_reserve lin3e707_cost lin3e213_train lin3e216_room lin3e123_tg lin3e131_foldw lin3e136_foldv lin3e731_render lin3e51_wakef lin3f14_child lin3xs6_z_f14_child lin3f14_frozen lin3xs6_z_f14_frozen lin3e714_train lin3xs6_z_e714_train lin3e707_token lin3f11_child lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3e93_sweep.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3x04_pass.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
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
     destruct (lin3xs6_z_f10_guard.unwrap_r (r+1) Y 0 w s g R1 Y0 ltac:(lia) L1
       ltac:(pose proof (Bd w ltac:(lia));lia) Ghi) as (a & E & M).
     exists a. rewrite E. split;[reflexivity|]. replace (w+0-1) with (w-1) by lia. exact M.
   + cbn [app length] in *. inversion F as [|? ? (Lo & Hi) T];subst.
     destruct (lin3xs6_z_f10_guard.unwrap_r (r+1) Y 0 w s x R1 Y0 ltac:(lia) L1
       ltac:(pose proof (Bd w ltac:(lia));lia) Hi) as (a & E & M).
     change (lin3e105_skel.flipH 0) with 1 in M. change (if Nat.eqb 0 1 then w else w-1) with (w-1) in M.
     destruct (lin3xs6_z_i39_walk.markers_Y (r+1) Y K1 1 (p4 (P0K k)) xs g R1 Y0 ltac:(discriminate) (w-1) _ a ltac:(lia)
       ltac:(intros y Hy;apply Bd;lia) T M) as (d & V & D).
     exists d. cbn [vtrain]. rewrite E. split;[exact V|].
     replace (w+S (length xs)-1) with (w-1+length xs+1) by lia. exact D.
 - pose proof (lift_reserve r _ Y _ _ _ _ _ ltac:(unfold rOK in R0;lia) X0 ltac:(lia) Lf L) as L1.
   destruct (lin3xs6_z_i39_walk.markers_Y (r+1) Y KE 0 (p4 (P0K k)) xs g R1 Y0 ltac:(discriminate) w _ s ltac:(lia)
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
   destruct (lin3xs6_z_v04_frozen.frozen_k r _ 1 q p s g c R0 X ltac:(lia) Rm Sc G Cc H) as (a & Eq & Pw' & Bw & Next).
   cbn [Nat.eqb lin3e105_skel.flipH] in Next.
   destruct (lin3xs6_z_v04_frozen.units_k r P 0 (S q) a p R0 L P1 ltac:(lia) ltac:(lia) Next) as (d & V & Last).
   destruct (lin3xs6_z_v04_frozen.end_false_k r _ 0 (S q+p) d (g-bneed p)%N R0 X ltac:(lia)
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
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) H). destruct b;nia. }
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Tb:t<=P0K k) by lia. assert (PKe:PK k=2*P0K k+2) by reflexivity.
 destruct (lin3xs6_z_x04_series.series_walkT 17 k g t _ u _ R0 K Ser false (PK k+4) d0
   ltac:(unfold PK;lia) ltac:(destruct b;lia) D0) as (d1 & w & xs & obj & len & Step & Lv & W0 & Bx & _ & I & Eq).
 fold b in Lv. rewrite OM in I.
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z) by (apply compare_p4;unfold upperP,Pnx;lia).
 pose proof (proj1 (proj1 (last_gap k K))) as Glo.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 rewrite OM in W0.
 destruct (gap_entryM 17 k b w xs g (p4 (upperP k)) d1 R0 R1 K ltac:(destruct b;lia) ltac:(destruct b;lia) Bx Up
   (lift_ok 17 (upperP k) w R0 ltac:(destruct b;lia)) ltac:(lia) Lv) as (e & V & Me).
 change (17+1)%Z with 18%Z in Me.
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vtrainC_okL _ _ _ P)
   (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Step (lin3f79_base.vtrainC_okL _ _ _ V))) as Run.
 exists e,(if b then w+length xs-1 else w+length xs+1),(resM b xs g). do 2 eexists. split;[exact Run|].
 split;[destruct b;exact Me|].
 split;[unfold resM;destruct b;[destruct xs|];auto|].
 split;[destruct b;lia|].
 assert (J:finalPlan n h<>[]).
 { unfold finalPlan. intro X. apply (f_equal (@length _)) in X.
   rewrite plan_length in X. discriminate. }
 unfold incoming,rearRuns. fold k. change (S m+2) with k.
 rewrite (reset_G k g _ J). rewrite (Eq R),!markers. reflexivity.
Qed.
Definition exitAt (x:exitKind) mg Y w c :=
 match x with XE=>margin mg Y KE 0 w c | XK=>margin mg Y K1 1 w c | XV=>margin mg Y KV 0 w c end.
Theorem older_front k q rear x w c s :
 let P:=upperP k in let L:=length (previousGaps k q) in
 7<=k -> 0<L -> 64<=w -> w+L<=limit P ->
 (c=3 \/ x=XK /\ c=5) ->
 exitAt x 18 (p4 P) w c s ->
 exists e obj len,lin3f79_base.StepOKL s obj len e /\
  rowAt 19 P (exitF x) (w+L-(match x with XV=>1 | _=>0 end)) 3 e /\
  den (trailRuns (previousGaps k q) rear) 0inf=obj (den rear 0inf).
Proof.
 intros P L K7 Pos Q Lim Cc M0.
 destruct (large_scale k ltac:(lia)) as (Big & _).
 assert (P128:128<=P) by (unfold P,upperP,Pnx,PK;lia).
 pose proof (four_pos P) as Fp.
 assert (Y64:(64<=p4 P)%Z) by (apply big_price;exact P128).
 assert (R19:rOK 19) by (unfold rOK;lia).
 assert (M:exitAt x 19 (p4 P) w c s).
 { destruct x;exact (lin3xs6_z_i06_rear.margin_mono 18 19 (p4 P) _ _ _ _ _ ltac:(lia) ltac:(lia) M0). }
 destruct (lin3e715_saved.saved_gaps k q K7) as (_ & Tg). change (upperP k) with P in Tg.
 unfold L in *. destruct (previousGaps k q) as [|g0 gs];[cbn [length] in Pos;lia|].
 pose proof (Forall_inv Tg) as ((Lo & Hi) & R3). pose proof (Forall_inv_tail Tg) as Tg2.
 cbn [length] in Lim.
 pose proof (small_cost P w P128 ltac:(unfold limit in Lim;lia)) as Sc.
 pose proof (BQ_ge w) as Bw.
 assert (G5:(mkGc K1 5 w<=Z.of_N g0)%Z) by (unfold mkGc;lia).
 assert (Tail:exists e,vtrain s (g0::gs)=Some e /\
   rowAt 19 P (exitF x) (w+S (length gs)-(match x with XV=>1 | _=>0 end)) 3 e).
 { destruct x;cbn [exitAt exitF] in *.
   - destruct Cc as [->|(X & _)];[|discriminate].
     destruct (tagged_train 19 P KE 0 (g0::gs) ltac:(lia) P128 ltac:(discriminate) Tg w s Q Lim M) as (e & E & Me).
     exists e. split;[exact E|]. rewrite Nat.sub_0_r. exact Me.
   - destruct Cc as [->|(_ & ->)].
     + destruct (tagged_train 19 P K1 1 (g0::gs) ltac:(lia) P128 ltac:(discriminate) Tg w s Q Lim M) as (e & E & Me).
       exists e. split;[exact E|]. rewrite Nat.sub_0_r. exact Me.
     + destruct (lin3xs6_z_f10_guard.marker_r 19 (p4 P) K1 1 w 5 s g0 R19 Y64 Q ltac:(discriminate) M G5 Hi) as (d & Vd & Md).
       rewrite R3 in Md.
       destruct (tagged_train 19 P K1 1 gs ltac:(lia) P128 ltac:(discriminate) Tg2 (S w) d ltac:(lia) ltac:(lia) Md) as (e & E & Me).
       exists e. split;[cbn [vtrain];rewrite Vd;exact E|].
       replace (w+S (length gs)-0) with (S w+length gs) by lia. exact Me.
   - destruct Cc as [->|(X & _)];[|discriminate].
     destruct (lin3xs6_z_i05_turn.turn_v 19 (p4 P) 0 w s g0 R19 Y64 Q M ltac:(lia) Hi) as (d & Vd & Md).
     rewrite R3 in Md.
     destruct (tagged_train 19 P KE 0 gs ltac:(lia) P128 ltac:(discriminate) Tg2 w d Q ltac:(lia) Md) as (e & E & Me).
     exists e. split;[cbn [vtrain];rewrite Vd;exact E|].
     replace (w+S (length gs)-1) with (w+length gs) by lia. exact Me. }
 destruct Tail as (e & E & Me).
 exists e. do 2 eexists. split;[exact (lin3f79_base.vtrainC_okL _ _ _ E)|]. split;[exact Me|].
 rewrite trailRuns_den,markers. reflexivity.
Qed.
