From L3 Require lin3d25_comp lin3d27_death lin3e197_bounds lin3e197_guard lin3e206_toll lin3e358_entry lin3e35_kap lin3e91_chain lin3e96_ind.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e91_chain.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3d25_comp lin3d27_death.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e96_ind lin3e91_chain.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4.
Local Open Scope nat_scope.
Lemma room_gap m (a:nat) gd d :
 (lin3e206_toll.credit m+d<=Z.of_nat a)%Z -> (lin3e91_chain.thrD m<=Z.of_nat a)%Z ->
 (Z.of_nat gd=lin3e91_chain.gfar (S m) (lin3e96_ind.Fb0of m (N.of_nat a))-4
     -lin3d25_comp.Uout (P0K (S (S m)+2))-lin3d27_death.Kd (P0K (S (S m)+2)))%Z ->
 lin3e358_entry.room_after m gd d.
Proof.
 intros A T G.
 pose proof (lin3e197_guard.regular_gap m (N.of_nat a) ltac:(rewrite nat_N_Z;exact T)) as V. cbv zeta in V.
 rewrite V,nat_N_Z in G.
 intros k K. set (ka:=(S (S m)+2)%nat) in *. set (p:=P0K ka) in *.
 pose proof (lin3e206_toll.toll_ceiling _ _ (lin3e197_bounds.enabled ka 0 k ltac:(unfold ka;lia) ltac:(lia) K)) as T1.
 pose proof (proj1 (lin3e197_guard.range0 m)) as E0. unfold lin3e206_toll.credit in A. fold ka p in A. fold p in T1.
 change (0<=lin3e197_guard.minGap m)%Z in E0. lia.
Qed.
