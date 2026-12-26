(* lin3xs6_z_w32_cthree: lin3w32_cthree WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w32_cthree. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e136_foldv lin3e17_law lin3e20_zone lin3e213_train lin3e216_room lin3e220_choice lin3e221_loop lin3e223_place lin3e223_token lin3e35_kap lin3e699_guard lin3e700_space lin3e705_end lin3e707_cost lin3e707_token lin3e709_walk lin3e712_rest lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e731_render lin3e787_stop lin3e93_sweep lin3f01_guard lin3f01_site lin3f10_guard lin3xs6_z_f10_guard lin3f11_child lin3f15_child lin3f79_base lin3v16_three lin3xs6_z_v16_three lin3v16_threes lin3xs6_z_v16_threes lin3x04_exits lin3xs6_z_x04_exits lin3x04_pass lin3xs6_z_x04_pass.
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
From L3 Require Import lin3e712_rest lin3e220_choice lin3e223_token lin3e223_place lin3e35_kap lin3e700_space lin3e705_end lin3e787_stop lin3e699_guard lin3f01_site lin3f01_guard lin3e93_sweep.
From L3 Require Import lin3e705_end lin3e709_walk lin3f01_site lin3f01_guard lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e707_cost lin3e213_train lin3e216_room lin3e136_foldv lin3e731_render lin3e17_law lin3e714_train lin3xs6_z_e714_train lin3e707_token lin3f11_child lin3e93_sweep lin3x04_pass lin3xs6_z_x04_pass lin3x04_exits lin3xs6_z_x04_exits.
From L3 Require Import lin3w32_cthree.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Theorem three_exit n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> chooseStop k q=CrossThree -> tailArith k q CrossThree -> 4<=turnsLeft (S n) (20+4*q) ->
 trailExit n CrossThree (20+4*q) (3*PK k+8).
Proof.
 intros k q K7 K4 Stop Ar U4. unfold trailExit. cbv zeta. fold k q. intros rear h a t g R Fb TD Pay.
 set (p:=2*PK k+3).
 pose proof (room_to_cross n K7) as Room. fold k q in Room.
 pose proof (last_room n K7) as Room2. fold k q in Room2.
 destruct (turn_facts n q Room) as (_ & J & _).
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (lin3v16_threes.three_price n q s mm K7 eq_refl Stop CD) as (Rg & Cg & Bc & Cr & Res).
 cbv zeta in Rg,Cg,Bc,Cr,Res. fold k in Rg,Cg,Bc,Cr,Res.
 change (S (2+(3+2*(q+2)))) with (2+S (3+2*(q+2))) in Hg.
 rewrite J in HR,Hg,Rg,Cg,Bc,Cr,Res.
 set (i:=20+8*(q+2)) in *. set (d:=3+2*(q+2)) in *.
 set (w:=lowerGap k i d (bigToken s mm)) in *.
 set (cr:=N.of_nat (residueM k (i+2) (2+S d) w)) in *.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 assert (Eh:h=18+4*q+2) by lia. assert (Eh2:h=20+4*q) by lia. subst t. rewrite <-Hg in Rg,Cg.
 rewrite <-Eh2 in U4.
 destruct (lin3v16_three.three_series n q g Room Room2 Stop Ar Pay) as (Ser & U1 & Sm & A4 & Xa & N0).
 fold k in Ser. fold d in Ser,Sm. rewrite <-Eh in Ser,Sm. rewrite <-Ea in Ser.
 set (u:=turnsLeft (S n) h) in *. set (b:=lastSide false u).
 destruct (child_entered n h a (S d) g R Fb K7 K4 Ser ltac:(lia) U4 Sm Pay Cg)
   as (e & w0 & c & obj & len & Run & Mg & Cc & Sz & I).
 fold k u b in Run,Mg,Cc,Sz,I. rewrite Rg in Cc.
 assert (HI:den R 0inf=itemV (Bword (PK k) cr) (den O 0inf)).
 { rewrite HR. unfold cr. exact (lin3f15_child.older_item k _ O). }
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
