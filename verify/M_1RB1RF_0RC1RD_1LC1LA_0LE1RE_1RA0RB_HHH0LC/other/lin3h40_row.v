From L3 Require lin3e229_hit lin3e267_law lin3e270_range lin3e271_full lin3e274_return lin3e288_class lin3e288_reserve lin3e35_kap lin3e38_lvl lin3e41_tow lin3e42_fast lin3e525_tick lin3e526_scan lin3e557_hit lin3e581_paid lin3e581_range lin3e582_route lin3e93_sweep lin3e9_inv lin3h24_row lin3h32_line lin3h38_accept lin3h40_route.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e526_scan lin3e288_class lin3e288_reserve lin3h24_row lin3e271_full lin3e9_inv lin3e525_tick lin3e38_lvl lin3e42_fast lin3h32_line lin3e229_hit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h40_route lin3e582_route lin3e581_paid lin3e581_range lin3e267_law lin3e270_range.
Local Open Scope Z_scope.
Definition rowRoute (e:ldat) (W:Z) (x:nat -> Z) (U:nat) : Prop :=
 LvD e /\ RegA (dP e) /\ (4<=dP e)%nat /\ 4<=dlam e /\ 0<=W /\
 (forall u, (u<=U)%nat -> massG e W (dlam e^Z.of_nat u) (x u)) /\
 (forall u k v, (k<=u)%nat -> (u+k<=U)%nat -> massG e W (cfL (dlam e) u k) v -> okG e v) /\
 (forall u1 k1 u2 k2 b c d, massG e W (cfL (dlam e) u1 k1) b -> massG e W (cfL (dlam e) u2 k2) c ->
   0<=hitY (dP e) b c d -> accepts (dP e) (hitY (dP e) b c d)).
Theorem route_full e G a b c r rs :
 let P:=dP e in let d:=lastPaid P r rs in
 LvD e -> RegA P -> scanned e r rs -> rich P G -> 0<=a -> 0<=b -> 4*b<=4^Z.of_nat P -> 0<=c -> 4*c<=4^Z.of_nat P ->
 b<=d -> 4*d<=4^Z.of_nat P ->
 accepts P (hitY P b c d) ->
 fullRoute e r rs (train_cost P b c) (save P G a b) /\
 0<=hitValue P d (Z.of_N (train_cost P b c)) /\
 4*hitValue P d (Z.of_N (train_cost P b c))<=p4 (2*S P+2).
Proof.
 intros P d D R Sc Ri A B Bu C Cu O Du W.
 pose proof (max_width _ D) as M. fold P in M.
 assert (P2:(2<=P)%nat) by (destruct R as [[X _] _];lia).
 pose proof (linear_quad P P2) as Lq.
 assert (E:hitValue P d (Z.of_N (train_cost P b c))=hitY P b c d).
 { unfold P. rewrite (train_price e b c D B C). apply hit_closed. exact (proj1 R). }
 set (q:=4^Z.of_nat P) in *. assert (Q:0<q) by (apply Z.pow_pos_nonneg;lia).
 assert (Y:hitY P b c d=q*(32+128*(d-b))-15*Z.of_nat P-26-b-4*c).
 { Local Transparent hitY. unfold hitY. reflexivity. Local Opaque hitY. }
 assert (Y0:0<=hitY P b c d).
 { rewrite Y. assert (0<=q*(d-b)) by (apply Z.mul_nonneg_nonneg;lia). lia. }
 assert (Y1:4*hitY P b c d<=p4 (2*S P+2)).
 { rewrite Y,p4_eq. replace (Z.of_nat (2*S P+2)) with (Z.of_nat P+Z.of_nat P+4) by lia.
   rewrite !Z.pow_add_r by lia. fold q. change (4^4) with 256.
   assert (q*(4*d)<=q*q) by (apply Z.mul_le_mono_nonneg_l;lia).
   assert (0<=q*b) by (apply Z.mul_nonneg_nonneg;lia).
   assert (1*q<=q*q) by (apply Z.mul_le_mono_nonneg_r;lia). lia. }
 split;[|rewrite E;exact (conj Y0 Y1)].
 split;[exact Sc|]. split;[exact (lin3e557_hit.cost_floor e b c D B C)|].
 assert (T:2*hitValue P d (Z.of_N (train_cost P b c))<=5*4^Z.of_nat (2*S P+2)).
 { rewrite E. rewrite p4_eq in Y1. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (2*S P+2)) ltac:(lia) ltac:(lia)). lia. }
 split;[|split].
 - fold P. fold d. apply accepted_route;[rewrite E;exact (conj Y0 Y1)|rewrite E;exact W].
 - exact (rich_gap P G a b R Ri A Bu).
 - fold P. apply (lin3e274_return.return_reserve P (dM e) d _ R M);[lia|exact T].
Qed.
Theorem upper_cert ka i b c d :
 let j:=childH ka i in let P:=sizeAt ka i in
 (6<=ka)%nat -> (2<=i)%nat -> (2*S j<=PbK ka)%nat -> (j<=PL ka 2)%nat ->
 b mod mZ j=residue ka j i -> c mod mZ j=residue ka j i ->
 0<=hitY P b c d -> accepts P (hitY P b c d).
Proof.
 intros j P K I J U B C Y0.
 assert (E:hitValue P d (hitCost P b c)=hitY P b c d)
   by (apply hit_closed;exact (lin3e38_lvl.regPL ka _ ltac:(lia))).
 exists j,j,0%nat. rewrite <-E. rewrite <-E in Y0.
 exact (lin3h38_accept.upper_accepts ka i b c d K I J U B C Y0).
Qed.
Theorem upper_row ka i e W x U :
 let j:=childH ka i in
 (6<=ka)%nat -> (2<=i)%nat -> (2*S j<=PbK ka)%nat -> (j<=PL ka 2)%nat -> dP e=sizeAt ka i ->
 LvD e -> RegA (dP e) -> (4<=dP e)%nat -> 4<=dlam e -> 0<=W ->
 (forall u, (u<=U)%nat -> massG e W (dlam e^Z.of_nat u) (x u)) ->
 (forall u k v, (k<=u)%nat -> (u+k<=U)%nat -> massG e W (cfL (dlam e) u k) v -> okG e v) ->
 (forall u k v, massG e W (cfL (dlam e) u k) v -> v mod mZ j=residue ka j i) ->
 rowRoute e W x U.
Proof.
 intros j K I J H Sz HD HR H4 Hl HW Hin Htest Hcl.
 split;[exact HD|]. split;[exact HR|]. split;[exact H4|]. split;[exact Hl|]. split;[exact HW|]. split;[exact Hin|].
 split;[exact Htest|]. intros u1 k1 u2 k2 b c d Mb Mc Y0. rewrite Sz in *.
 exact (upper_cert ka i b c d K I J H (Hcl _ _ _ Mb) (Hcl _ _ _ Mc) Y0).
Qed.
