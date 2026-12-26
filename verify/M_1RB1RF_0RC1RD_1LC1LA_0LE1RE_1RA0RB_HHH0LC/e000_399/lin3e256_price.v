From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e16_child lin3e19_cert lin3e27_geo lin3e27_merge lin3e27_law lin3e28_cert lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e224_cross lin3e230_fire lin3e236_measure lin3e236_deposit lin3e41_tow lin3e38_fin.
Import ListNotations.
From L3 Require Import lin3e38_k2 lin3e223_place lin3e229_facts lin3e38_up lin3e237_value lin3e229_hit lin3e229_test lin3e230_cost.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition price_call ka w :=
 let P:=upperP ka in
 carF lam2 (kap2K ka) (M2K ka) (KR P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
  (4*Z.of_nat (qHigh ka)+8) (5*4^Z.of_nat (qHigh ka))
  (CD P) (FF (pc3 P)) (Z.of_nat (pc3 P)) (phi3 P 0) (final3 P)
  (Z.of_nat (debc (pc3 P))+U16' P) (qHigh ka) (ka+5) (ka+6) w.
Lemma div_exact15 x : (15*x) mod 15=0 /\ (15*x)/15=x.
Proof. rewrite Z.mul_comm,Z.mod_mul,Z.div_mul by lia. auto. Qed.
Local Opaque phi3 final3.
Lemma paid_call ka w d rs g gf rho m s inc :
 let st:lst:=(rs,bigSix ka,Some g,Some gf) in
 let P:=upperP ka in let u:=highLast ka d st in
 let a:=deposit s m inc in let B:=bOf (third ka) s in
 fits ka d st -> passesU ka w d st -> 0<=thirdGap P gf ->
 measured ka u g rho m s inc ->
 price_call ka w d rs g gf =
 Some (removelast (newLv (KR P) d rs),Z.of_N a,thirdGap P gf-Z.of_N B).
Proof.
 intros st P u a B F (Y & L & W) H M.
 destruct (measured_data _ _ _ _ _ _ _ M) as (E & D).
 fold P a B in E,D. set (x:=hitValue P u (Z.of_N g)) in *.
 set (y:=Z.of_N gf-(Z.of_nat (debc (pc3 P))+U16' P)).
 assert (G:y=thirdGap P gf) by (unfold y,thirdGap,pc3;lia).
 assert (J:(0<=?y)=true) by (apply Z.leb_le;lia).
 set (eb:=price3 P u g-15*phi3 P 0+15*final3 P) in *.
 set (ex:=yield3 P u g) in *.
 change ((if (capSb lam2 (kap2K ka) (M2K ka) d rs && (0<=?x) &&
  (2*x<=?5*4^Z.of_nat (qHigh ka)) &&
  winC (qHigh ka) (ka+5) (ka+6) w (Z.to_N x mod 4^N.of_nat (S (ka+6))) &&
  (0<=?y) && (ex mod 15=?0) && (eb mod 15=?0))%bool
  then Some (removelast (newLv (KR P) d rs),6+ex/15,y-eb/15) else None)=Some (removelast (newLv (KR P) d rs),Z.of_N a,thirdGap P gf-Z.of_N B)).
 change (capSb lam2 (kap2K ka) (M2K ka) d rs=true) in F.
 fold P u in Y,L,W. fold x in Y,L,W. change (winC (qHigh ka) (ka+5) (ka+6) w (Z.to_N x mod 4^N.of_nat (S (ka+6)))=true) in W.
 rewrite F,(proj2 (Z.leb_le _ _) Y),(proj2 (Z.leb_le _ _) L),W,J.
 rewrite <-E,<-D.
 rewrite !(proj1 (div_exact15 _)),!(proj2 (div_exact15 _)).
 rewrite G. replace (6+(Z.of_N a-6)) with (Z.of_N a) by lia. reflexivity.
Qed.
