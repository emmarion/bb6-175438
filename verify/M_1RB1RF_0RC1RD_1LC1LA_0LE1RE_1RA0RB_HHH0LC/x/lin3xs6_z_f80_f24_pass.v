(* lin3xs6_z_f80_f24_pass: lin3f80_f24_pass WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f80_f24_pass. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e223_place lin3e331_unit lin3e38_lvl lin3e41_tow lin3e437_six lin3e554_source lin3e653_start lin3e659_bound lin3e664_prefix lin3e668_law lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e720_second lin3e725_tag lin3e93_sweep lin3f16_older lin3xs6_z_f16_older lin3f79_base.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e720_second lin3e223_place lin3e93_sweep.
From L3 Require Import lin3e331_unit lin3e714_reserve lin3xs6_z_e714_reserve lin3e659_bound lin3e716_iter lin3e714_train lin3xs6_z_e714_train lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e664_prefix lin3e725_tag lin3e720_second lin3e668_law lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3f80_f24_pass.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA rearAfter horizonX.
Theorem second_gaps r k C q s :
 let P2:=Pnx (upperP k) in let d:=secondD k in let r2:=initialUpper k in
 let m:=finalCall C in let x:=horizonX k in let w:=wideMarker d r2 m in
 (1<=r)%Z -> 7<=k -> 64<=q -> q+m<=limit P2 ->
 margin r (p4 P2) K1 1 q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  margin r (p4 P2) K1 1 (q+w) 3 e /\ w<=m/2 /\
  forall B,den (secondTail k C B) 0inf=obj (den (rearAfter d r2 x (x/2) (S (m-x)) B) 0inf).
Proof.
 intros P2 d r2 m x w R K Q Lim A.
 pose proof (plain_second k K) as Pl. fold d r2 in Pl.
 destruct (emitted_tags d r2 m Pl) as (Len & Tg). fold w in Len,Tg.
 destruct (usable d r2 m (proj1 Pl)) as (Wm & _). fold w in Wm.
 pose proof (Nat.Div0.mul_div_le m 2) as Hm.
 change (dP d) with P2 in Tg.
 assert (L:128<=P2) by (pose proof (proj1 (regPL k 1 ltac:(lia))) as F1;change (976<=upperP k) in F1;unfold P2,Pnx;lia).
 assert (Lim2:forall gs:list N,length gs=w -> q+length gs<=limit P2) by (intros gs ->;lia).
 destruct (tagged_train r P2 K1 1 _ R L ltac:(discriminate) Tg q s Q
   (Lim2 _ Len) A) as (e & E & Me).
 rewrite Len in Me.
 do 2 eexists. exists e. split;[exact (lin3f79_base.vtrainC_okL _ _ _ E)|]. split;[exact Me|]. split;[exact Wm|].
 intro B. unfold secondTail. cbv zeta. fold d r2 m x w. rewrite trailRuns_den,markers. reflexivity.
Qed.
