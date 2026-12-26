From L3 Require lin3e123_tg lin3e136_foldv lin3e206_toll lin3e221_loop lin3e476_step lin3e608_fold lin3e681_scale lin3e683_fold lin3e683_rank lin3e684_fund lin3e93_sweep.
From Coq Require Import Arith Lia ZArith NArith List.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e476_step lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e584_plan.altitude lin3e597_height.contactHeight reserve_at.
From L3 Require Import lin3e681_scale lin3e683_rank lin3e683_fold lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque leafAt countItems lin3e605_dispatch.inRange lin3e573_guard.nextHeight.
From L3 Require Import lin3e684_fund lin3e608_fold lin3e123_tg lin3e206_toll lin3e136_foldv lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque p4 vsweepV mass rank longReserve lin3e502_close.reserve_fits.
Inductive endTests (m T:nat) (I:Z) (u:nat) : bool -> sst -> Prop :=
| endsM h :
 h<=1 -> (12*Z.of_nat u+3<=I+Z.of_nat h*p4 (S u))%Z ->
 (credit m+3*p4 (reserve_at false u)<=
    Z.of_nat T+I+p4 (S u)-4*Z.of_nat u-1)%Z ->
 endTests m T I u false (KV,[h],u,I)
| endsF c r :
 Nat.odd m=true -> (1<=c)%Z ->
 (credit m+12*Z.of_nat u+12<=p4 (u-17))%Z ->
 fitsT (K1,[],u,I) ((K1,0,u,r),c) ->
 endTests m T I u true (K1,[],u,I).
Theorem deep_fold n xs s W G a y t u I :
 let T:=mass s W G a (ilenV xs) in let m:=S n in
 8<=level n -> leafAt (level n)<=rank s+countItems xs ->
 Rep s W G -> vsweepV s xs=Some y -> endTests m T I u t y ->
 longReserve m t u /\ foldGate m t u T I (counted m s W G a (itemsV xs)).
Proof.
 intros T m K L R V E. destruct E as [h H P B|c r O C F A].
 - pose proof (sweep_deep n _ _ _ _ _ _ K L V false) as D.
   split;[exact D|]. exact (toMarker _ _ _ _ _ _ _ _ _ _ (proj1 D) R (sweep_lawCV _ _ _ V) H P B).
 - pose proof (sweep_deep n _ _ _ _ _ _ K L V true) as D.
   split;[exact D|]. exact (toFrozen _ _ _ _ _ _ _ _ _ _ _ (proj1 D) R (sweep_lawCV _ _ _ V)
      O (proj1 (proj2 D)) C F A).
Qed.
