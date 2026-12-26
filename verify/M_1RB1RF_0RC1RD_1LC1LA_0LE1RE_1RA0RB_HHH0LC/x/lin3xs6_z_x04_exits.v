(* lin3xs6_z_x04_exits: lin3x04_exits WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x04_exits. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e105_skel lin3e108_l1s lin3e112_join lin3e136_foldv lin3e17_law lin3e20_zone lin3e213_train lin3e216_room lin3e220_choice lin3e221_loop lin3e223_place lin3e223_token lin3e35_kap lin3e37_lean lin3e699_guard lin3e700_space lin3e705_end lin3e706_join lin3e706_single lin3e707_cost lin3e707_token lin3e709_walk lin3e712_rest lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e731_render lin3e787_stop lin3e93_sweep lin3f01_enter lin3f01_guard lin3f01_site lin3f10_guard lin3xs6_z_f10_guard lin3f11_child lin3f15_child lin3f16_gates lin3f16_price lin3f79_base lin3v04_band lin3v04_series lin3v08_full lin3xs6_z_v08_full lin3v16_one lin3xs6_z_v16_one lin3x04_pass lin3xs6_z_x04_pass.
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
From L3 Require Import lin3e712_rest lin3e37_lean lin3e108_l1s lin3e220_choice lin3e223_token lin3e223_place lin3e35_kap lin3e700_space lin3e705_end lin3e787_stop lin3f01_enter lin3e699_guard lin3f01_site lin3f01_guard lin3e93_sweep.
From L3 Require Import lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3f01_site lin3f01_guard lin3e112_join lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e707_cost lin3e213_train lin3e216_room lin3e136_foldv lin3e731_render lin3e17_law lin3e714_train lin3xs6_z_e714_train lin3e707_token lin3f11_child lin3e93_sweep lin3x04_pass lin3xs6_z_x04_pass.
From L3 Require Import lin3x04_exits.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Definition trailExit n mode (hh cb:nat) : Prop :=
 let k:=level n in let q:=lastTurn k in
 forall rear h a t g R Fb,
  tailData n q rear mode h a t g R -> (L6K k<=g)%N ->
  h=hh /\ exists e w c x obj len,
   lin3f79_base.StepOKL (scE (S n) Fb) obj len e /\ exitAt x 18 (p4 (upperP k)) w c e /\ (c=3 \/ x=XK /\ c=5) /\
   turnsLeft (S n) h*(PK k+3)+cb+1<=w<=turnsLeft (S n) h*(PK k+3)+cb+2+P0K k /\
   incoming (S n) (tailSeed (S n)+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
    =obj (den (trailRuns (previousGaps k q) rear) 0inf).
Theorem merge_exit n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3v04_band.fullBand k q -> 4<=turnsLeft (S n) (20+4*q) ->
 trailExit n MergeTwo (20+4*q) (3*PK k+8).
Proof.
 intros k q K7 K4 B U4. unfold trailExit. cbv zeta. fold k q. intros rear h a t g R Fb TD Pay.
 set (p:=2*PK k+3).
 pose proof (lin3e787_stop.stop_exact k q K7 eq_refl) as Test. rewrite (lin3v04_band.full_stop _ _ B) in Test.
 pose proof (room_to_cross n K7) as Room. fold k q in Room.
 pose proof (last_room n K7) as Room2. fold k q in Room2.
 destruct (turn_facts n q Room) as (_ & J & _).
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (lin3v08_full.merge_price n q s mm K7 eq_refl B Test CD) as ((Rg & Cg & Bc & Cr) & Res).
 cbv zeta in Res. fold k in Rg,Cg,Bc,Cr,Res.
 pose proof Test as Test0. cbv beta iota zeta delta [stopSpec] in Test0.
 destruct Test0 as (_ & En & Bad).
 rewrite J in HR,Hg,Rg,Cg,Bc,Cr,Res.
 set (i:=20+8*(q+2)) in *. set (d:=3+2*(q+2)) in *.
 set (w:=lowerGap k i d (bigToken s mm)) in *.
 set (cr:=N.of_nat (residueM k (i+2) (2+S d) w)) in *.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 assert (Eh:h=18+4*q+2) by lia. assert (Eh2:h=20+4*q) by lia. subst t. rewrite <-Hg in Rg,Cg.
 rewrite <-Eh2 in U4.
 destruct (lin3v04_series.merge_series n q g Room Room2 En Bad Pay) as (Ser & U1 & Sm & A4 & Xa & N0).
 fold k in Ser. fold d in Ser,Sm. rewrite <-Eh in Ser,Sm. rewrite <-Ea in Ser.
 set (u:=turnsLeft (S n) h) in *. set (b:=lastSide false u).
 destruct (child_entered n h a (S d) g R Fb K7 K4 Ser ltac:(lia) U4 Sm Pay Cg)
   as (e & w0 & c & obj & len & Run & Mg & Cc & Sz & I).
 fold k u b in Run,Mg,Cc,Sz,I. rewrite Rg in Cc.
 assert (HI:den R 0inf=itemV (Bword (PK k) cr) (den O 0inf)).
 { rewrite HR. unfold cr. rewrite <-lin3f15_child.older_item,lin3f01_enter.older_runs. reflexivity. }
 pose proof (count_small n) as Cs. fold k in Cs.
 assert (K:3<=k) by lia.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Ub:u<=P0K k) by lia. assert (Tb:S d<=P0K k) by lia.
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia. }
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by lia.
 assert (Lim:w0+p+1<=lin3e714_train.limit (upperP k)).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe. unfold p. rewrite PKe in *. clear -Sz Mu Mv Tb Sq. destruct b;nia. }
 assert (Qc:w0+p+1<=(4*P0K k+16)^2).
 { rewrite Nat.pow_2_r. unfold p. rewrite PKe in *. clear -Sz Mu Mv Tb Sq. destruct b;nia. }
 pose proof (small_cost (P0K k) w0 ltac:(lia) ltac:(lia)) as V0.
 pose proof (small_cost (P0K k) (w0+p) ltac:(lia) ltac:(lia)) as V1.
 pose proof (small_cost (P0K k) (w0+p+1) ltac:(lia) ltac:(lia)) as V2.
 pose proof (LpN_Z p) as Lz. rewrite <-p4_eq,fourS in Lz.
 pose proof (compare_p4 (P0K k) p ltac:(unfold p;lia)) as Cp.
 pose proof (compare_p4 p (upperP k) ltac:(unfold p;lia)) as Cu.
 destruct Cr as (Clo & Chi). change (2*PK k+3) with p in Bc,Clo,Chi,Res.
 assert (Hc:if b then (c=3 \/ c=5) /\ margin 18 (p4 (upperP k)) K1 1 w0 c e
            else c=3 /\ margin 18 (p4 (upperP k)) KE 0 w0 c e).
 { destruct b.
   - split;[destruct Cc as [->|(_ & ->)];[left|right];reflexivity|exact Mg].
   - split;[destruct Cc as [->|(X & _)];[reflexivity|discriminate]|exact Mg]. }
 destruct (frozen_entryM 18 (upperP k) (PK k) b w0 c e cr
   ltac:(unfold rOK;lia) ltac:(lia) ltac:(fold p;lia) ltac:(destruct b;lia) ltac:(fold p;exact Lim)
   ltac:(fold p;lia) ltac:(fold p;lia) Bc ltac:(fold p;lia) ltac:(fold p;lia) Hc) as (e2 & E & Mf).
 fold p in Mf. rewrite Res in Mf.
 split;[exact Eh2|].
 exists e2,(if b then w0+p+4 else w0+p+2),3,(if b then XV else XK). do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.vitemVC_okL _ _ _ E))|].
 split;[destruct b;exact Mf|]. split;[left;reflexivity|].
 split;[clear -Sz Tb PKe;unfold p;destruct b;lia|].
 rewrite I,HI. reflexivity.
Qed.
Theorem one_exit n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> chooseStop k q=CrossOne -> tailArith k q CrossOne -> 4<=turnsLeft (S n) (18+4*q) ->
 trailExit n CrossOne (18+4*q) (PK k+4).
Proof.
 intros k q K7 K4 Stop Ar U4. unfold trailExit. cbv zeta. fold k q. intros rear h a t g R Fb TD Pay.
 pose proof (room_to_cross n K7) as Room. fold k q in Room.
 pose proof (last_room n K7) as Room2. fold k q in Room2.
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 pose proof (lin3f16_gates.previous_gates k q K7 eq_refl (proj1 Room)) as Gt.
 destruct (lin3f16_price.carried_token k _ _ s mm ltac:(lia) Gt CD) as ((T1 & T2) & T3).
 assert (Eg:Z.of_N g=(Z.of_N (bigToken s mm)-2)%Z).
 { rewrite Hg. rewrite N2Z.inj_sub;[reflexivity|]. unfold bigToken. lia. }
 rewrite <-Eg in T1,T2,T3.
 assert (Rg:lin3e105_skel.rN g=3).
 { unfold lin3e105_skel.rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod. exact T3. }
 pose proof (lin3e787_stop.stop_exact k q K7 eq_refl) as Bad. rewrite Stop in Bad.
 cbv beta iota zeta delta [stopSpec] in Bad.
 pose proof (four_pos (upperP k)) as Fp.
 rewrite <-Hh in U4.
 destruct (lin3v16_one.one_series n q g Room Room2 Gt Bad Ar Pay) as (Ser & U1 & Sm & A4 & Xa & N0).
 fold k in Ser. set (d:=3+2*(q+2)) in *. rewrite <-Hh in Ser,Sm. rewrite <-Ea in Ser.
 set (u:=turnsLeft (S n) h) in *. set (b:=lastSide false u). subst t.
 destruct (child_entered n h a d g R Fb K7 K4 Ser ltac:(unfold d;clear;lia) U4 Sm Pay ltac:(fold k;clear -T2 Fp;lia))
   as (e & w0 & c & obj & len & Run & Mg & Cc & Sz & I).
 fold k u b in Run,Mg,Cc,Sz,I. rewrite Rg in Cc.
 pose proof (count_small n) as Cs. fold k in Cs.
 split;[exact Hh|].
 exists e,w0,c,(if b then XK else XE),obj,len.
 split;[exact Run|]. split;[destruct b;exact Mg|].
 split;[destruct Cc as [->|(X & ->)];[left;reflexivity|right;rewrite X;split;reflexivity]|].
 split;[destruct b;lia|].
 rewrite I,HR. reflexivity.
Qed.
