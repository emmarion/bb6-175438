From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e476_step lin3e525_depth lin3e548_count lin3e584_plan lin3e584_space lin3e606_gate lin3e628_space lin3e686_select lin3e687_plan lin3e687_row lin3e691_law lin3e691_plan lin3e692_back lin3e692_law lin3e693_space lin3e694_back lin3e91_chain lin3e93_sweep lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e476_step lin3e584_plan lin3e584_space lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude amount lin3e642_pay.visits_left.
From L3 Require Import lin3e525_depth lin3e548_count lin3e606_gate lin3e687_row lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e546_gate.rootLimit lin3e602_seed.measuredSeed LevelInv.
From L3 Require Import lin3e686_select lin3e687_plan lin3e691_law lin3e691_plan lin3e692_back lin3e91_chain lin3e628_space lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque dbAt startDepth paidMarker.
From L3 Require Import lin3e692_law lin3e693_space lin3e694_back lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque paidOne.
Definition driveSize k z t u :=
 altitude k z+3<=reserve_at t u /\ u+3<=dbAt k z.
Definition driveReturn n (t:bool) u gd rho z dst :=
 let k:=level n in let Q:=driveDate z in let Fb:=Fb1R (S n) in
 let p:=altitude k z in let e:=dbAt k z in
 exists f,f<=gd /\ f mod 4=rho /\
 if t then paidOne n Fb Q p e (u-1) f dst else paidMarker n Fb Q p e u f dst.
Theorem early_return n t u gd rho src z :
 let k:=level n in
 LevelInv n t u gd rho src -> z+6<=k -> driveSize k z t u ->
 (Z.of_nat gd<=p4 (dbAt k z-1))%Z ->
 exists dst,src -[tm]->+ dst /\ driveReturn n t u gd rho z dst.
Proof.
 intros k A L [H T] G.
 assert (K:7<=k) by (unfold k,level;pose proof (proj1 A);lia).
 destruct (to_drive _ _ _ _ _ _ z A L H) as (c & Run & B & f & F & R & Stop).
 pose proof (proj2 (ceiling_count n (driveDate z) ltac:(fold k;lia) B)) as Room.
 pose proof (earlier_room n _ _ (Nat.le_succ_diag_r _) Room) as U.
 pose proof (Z.le_trans _ _ _ (proj1 (Nat2Z.inj_le _ _) F) G) as V.
 assert (S0:earlyBand k z u) by (unfold earlyBand;unfold reserve_at in H;destruct t;lia).
 pose proof (early_scale k z u K L S0) as Scale.
 destruct t.
 - destruct u as [|a];[unfold reserve_at in H;lia|].
   assert (W:frozenScale (dbAt k z) a).
   { unfold frozenScale. unfold wide_scales4 in Scale. unfold reserve_at in H. lia. }
   destruct (resume_one _ _ _ _ _ _ _ _ U W V Stop) as (dst & Step & Back).
   exists dst. split;[exact (progress_trans _ _ _ _ Run Step)|].
   exists f. replace (S a-1) with a by lia. exact (conj F (conj R Back)).
 - destruct (resume_marker _ _ _ _ _ _ _ _ U Scale V Stop) as (dst & Step & Back).
   exists dst. split;[exact (progress_trans _ _ _ _ Run Step)|].
   exists f. exact (conj F (conj R Back)).
Qed.
Lemma drive_selected k z t u :
 z+6<=k -> driveSize k z t u -> startDepth k (reserve_at t u)=z.
Proof.
 intros L [P H]. pose proof (altitude_mono k 0 z (Nat.le_0_l _)).
 destruct (touch_prices k z). pose proof (depth_iff k (reserve_at t u) z ltac:(lia)).
 pose proof (depth_iff k (reserve_at t u) (S z) ltac:(lia)).
 unfold reserve_at in *. destruct t;lia.
Qed.
